import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_96931__k13_aux
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 128
def zero : Sig := 0
def one : Sig := BitVec.allOnes 128
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)
def flipOp (d : Nat) := if d=2 then 3 else if d=3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d=0 ∨ d=1 ∨ (u=true ∧ d=2) ∨ (u=true ∧ d=3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [bin,flipOp,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d)=d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  all_goals simp_all [flipOp,allowed]
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S => S={target} ∧ proper target
  | k+1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S=insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k+1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k+1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Fin 128) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d=0 then bit i a && bit i b else if d=1 then bit i a || bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm,h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg,neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_,?_⟩
  · rintro rfl
    exact h.2 (by simp [neg,zero,one])
  · rintro rfl
    exact h.1 (by simp [neg,zero,one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime,bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e<4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,Bool.false_or,
        Bool.or_false,Bool.true_or,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx,hy,bit_neg,bit_prime]
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin,bit_zero,bit_one]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one]
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u=true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩ := bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := bin_laws b
  by_cases he : a=b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨norm_ne_one a,norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v=zero ∨ v=one) : Repr u w v := by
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
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → isNot g=false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g=false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime,bit_zero,bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c=1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' S', k' ≤ k+c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → ∀ g ∈ gs, isNot g=false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},by simp,Live.stop hp,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1)=1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [b_read]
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
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u=true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b => b=roots
  | p+1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c=combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p+1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p+1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero =>
    obtain rfl := h
    exact start
  | succ p ih =>
    obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩ := h
    exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x::xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs => List.Perm [goal] zs
  | s+1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a::b::rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h
    exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s+1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s+1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a + mass xs := by
  simp [mass]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept,mass_cons]
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a := by
  funext r
  simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a)=cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,if_pos h,if_pos (this.mpr h)]
  · simp only [cost,if_neg h,if_neg (fun x => h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  cases op <;> exact ⟨_,rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) :
    Available u bank (combine op a b) := by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) :
    Available u (w::bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p+1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h => available_cons _ h,
      by simp [cost,ca,cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b=combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x=cost a ∧ cost y=cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (comb d a b) := by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩ := comb_prime hd ha hb
  rw [e,←cx,←cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x=a ∨ x∈xs := by cases k <;> simp_all [kept]
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q+mass ws ≤ p+s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop =>
    exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,←(eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v
        apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S :=
  fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) =
    kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by
  cases k <;> simp [kept]
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by
  unfold comb
  split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih =>
    simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢
    exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p+s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev Row := Fin 128
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [r.isLt]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact bit_table (observe v) ⟨j,hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by
  funext r
  exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by
  funext r
  exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) :
    observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r
  simp only [observe,bit_bin,comb]
  split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept,hn,ha]
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by
  cases k <;> simp [kept]
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv
      simpa [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid,kept,h,hab,ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j=a <;>
        by_cases bj : j=b <;> simp_all [ka,kb]
    have hf : bin d a b ∉ tail := by
      intro hz
      exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b::kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a::b::rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
      ext j
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all [er]
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [←table_observe (neg (table f)),obs_neg,observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) :
    table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext
  intro r
  rw [bit_table,bit_prime,bit_table,bit_table]
  cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [←nrm_neg,←this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p+k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩ := pull_gate (c:=1) run (rep.imp id (fun h => ⟨rfl,h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l,V,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord=true) : w.map (nrm u)=w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e,List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map,Function.comp_def,table_observe]
  rw [e,nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,by simp,?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,by simp,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v=a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) :
    bit r (rename f a) = bit (f r) a := bit_table _ _
theorem observe_rename (f : Row → Row) (a : Sig) :
    observe (rename f a) = restrictRows f (observe a) := by funext r; exact bit_rename f a r
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) :
    rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext
  intro r
  simp only [bit_rename,bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) :
    Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩ := onto ⟨j,hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [bit_rename,bit_rename,hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j,hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j,hj⟩).symm)
  · exact (bit_rename f one ⟨j,hj⟩).trans ((bit_one _).trans (bit_one ⟨j,hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz,fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)),fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simpa using Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm
      obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hm
      exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u=false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) :
    ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
theorem reach_up {R u} {roots : List (Wire R)} {p bank} (h : Reach false roots p bank) : Reach u roots p bank := by
  have up {bank : List (Wire R)} {a} (h : Available false bank a) : Available u bank a :=
    h.imp id (Or.imp id (fun h => Bool.noConfusion h.1))
  induction h using Reach.ind with
  | start => exact Reach.start
  | two op h ha hb ih => exact Reach.two op ih (up ha) (up hb)
theorem lower_down {u roots T L} (h : Lower true roots T L) : Lower u roots T L := by
  cases u
  · exact fun p bank hr ha => h p bank (reach_up hr) (ha.imp id (Or.imp id (fun h => Bool.noConfusion h.1)))
  · exact h
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop :=
  ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L+1) := by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b,h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  have hr' : represented [] v := hr
  exact (hr'.resolve_left (by simp)) hv
theorem mass_append {R} (a b : List (Wire R)) : mass (a++b) = mass a + mass b := by
  simp [mass]
theorem mass_constants {R} (xs : List (Wire R)) (hc : ∀ x ∈ xs, Constant x) :
    mass xs = xs.length := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    have ha := hc a (by simp)
    simp only [mass_cons,List.length_cons,cost,if_pos ha,ih (fun x hx => hc x (by simp [hx]))]
    omega
theorem lower_slice {u} {roots other : List Sig} {T G : Sig} (pT : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true) (pG : proper G)
    (r : Row → Row) (eq : rename r T = G)
    (covered : ∀ a ∈ roots, Available u (other.map observe) (observe (rename r a)))
    (singles : Finset Sig) (necessary : ∀ a ∈ singles, Essential T roots a)
    (constant : ∀ a ∈ singles, Constant (observe (rename r a)))
    (L : Nat) (prior : Lower u other G L) : Lower u roots T (L + singles.card) := by
  classical
  intro p bank hh ha
  obtain ⟨k,S,hk,run,sub⟩ := reach_live pT nT nR hh ha
  have subS : singles ⊆ S := by
    intro a hs
    obtain ⟨i,j,hd,hiso⟩ := necessary a hs
    exact raw_required run roots a sub i j hd hiso
  let front := singles.toList ++ (S \ singles).toList
  have nd : front.Nodup := by
    simp only [front,List.nodup_append]
    refine ⟨Finset.nodup_toList _,Finset.nodup_toList _,?_⟩
    intro a ha b hb he
    subst b
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).2 (Finset.mem_toList.mp ha)
  have fe : front.toFinset=S := by ext a; simp [front,Finset.union_sdiff_of_subset subS]
  have run' := list_run run front nd fe
  have gc : restrictRows r (observe T) = observe G := (observe_rename _ _).symm.trans (congrArg observe eq)
  have supp : supply u (other.map observe) ((front.map observe).map (restrictRows r)) := by
    intro v hv
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
    rw [←observe_rename]
    exact covered a (sub _ (fe ▸ List.mem_toFinset.mpr hmem))
  have bound := projected_bound r run' (gc ▸ observe_proper pG) Reach.start supp
    (L:=L) (gc ▸ prior)
  have massLo : singles.card ≤ mass ((front.map observe).map (restrictRows r)) := by
    simp only [front,List.map_append,mass_append]
    let xs := (singles.toList.map observe).map (restrictRows r)
    have only : ∀ v ∈ xs, Constant v := by
      intro v hv
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
      obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
      rw [←observe_rename]
      exact constant _ (Finset.mem_toList.mp hmem)
    have sz := mass_constants xs only
    simp only [xs,List.length_map,Finset.length_toList] at sz
    change singles.card ≤ mass xs + _
    rw [sz]
    omega
  omega
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x
  simp [h.mem_erase_iff]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp =>
    have mem : T ∈ ws.toFinset := he.symm ▸ Finset.mem_singleton_self _
    exact out (List.mem_toFinset.mp mem)
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest=(ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,
        erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin,kept_fin,er,he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j=a <;>
        by_cases jb : j=b <;> simp_all [ka,kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept,ar,hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h
      exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset = _
      simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [←List.toFinset_card_of_nodup nd,eq]
      omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def Sep (T : Sig) (width : Nat) (pos negRow : Fin width → Row)
    (asig : Sig → BitVec width × BitVec width) : Prop :=
  (∀ i, bit (pos i) T = true ∧ bit (negRow i) T = false) ∧
  ∀ w i, (asig w).1.getLsbD i.val = bit (pos i) w ∧
    (asig w).2.getLsbD i.val = bit (negRow i) w
def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2
def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws
theorem covered_bit {n : Nat} {oriented : Bool} {sig : Sig → BitVec n × BitVec n} {ws : List Sig} {i : Fin n} :
    (covered oriented sig ws).getLsbD i.val = true ↔
    ∃ a ∈ ws, (column oriented (sig a)).getLsbD i.val = true := by
  induction ws with
  | nil => simp [covered]
  | cons a ws ih =>
    simp only [covered,BitVec.getLsbD_or,Bool.or_eq_true,ih,List.mem_cons,exists_eq_or_imp]
theorem cover_sound {u T k S} (h : Live u T k S) {ws : List Sig} (he : ws.toFinset=S)
    {width : Nat} {r s : Fin width → Row} {sig} (correct : Sep T width r s sig)
    (oriented : Bool) (zeroNot : oriented=true → u=false) :
    covered oriented sig ws = BitVec.allOnes width := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin width := ⟨j,hj⟩
  have yes := (correct.1 i).1
  have no := (correct.1 i).2
  rw [BitVec.getLsbD_allOnes]; simp only [hj,decide_true]
  apply (covered_bit (i:=i)).mpr
  cases oriented with
  | false =>
    obtain ⟨a,ha,hd⟩ := live_row_difference h (show bit (r i) T ≠ bit (s i) T by simp [yes,no])
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,Bool.false_eq_true,ite_false,BitVec.getLsbD_xor,(correct.2 a i).1,(correct.2 a i).2]
    cases hx : bit (r i) a <;> cases hy : bit (s i) a <;> simp_all
  | true =>
    obtain ⟨a,ha,hp,hn⟩ := mono_row_difference h (zeroNot rfl) yes no
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,ite_true,BitVec.getLsbD_and,BitVec.getLsbD_not,i.isLt,decide_true,
      Bool.true_and,(correct.2 a i).1,(correct.2 a i).2,hp,hn,Bool.not_false,Bool.and_self]
theorem cover_required {u T ws k} (h : Live u T k (List.toFinset ws)) {n : Nat} {r s : Fin n → Row} {sig}
    (correct : Sep T n r s sig) :
    covered (!u) sig ws = BitVec.allOnes n := by
  apply cover_sound h rfl correct
  simp
def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p
def masked (d a : Sig) := a &&& d
def availableB (u : Bool) (d : Sig) (pool : List Sig) (a : Sig) :=
  let m := masked d a
  m == zero || m == d || (pool.map (masked d)).any (fun v => v==m) ||
    (u && (let c := masked d (neg a); (pool.map (masked d)).any (fun v => v==c)))
theorem masked_eq {f : Row → Row} {d a b : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = masked d b) :
    restrictRows f (observe a) = restrictRows f (observe b) := by
  funext r
  have h := congrArg (bit (f r)) eq
  change bit (f r) a = bit (f r) b
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using h
theorem masked_zero {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = zero) : restrictRows f (observe a) = fun _ => false := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = false
  rw [bit_zero] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he
theorem masked_one {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = d) : restrictRows f (observe a) = fun _ => true := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = true
  rw [dom r] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he
def poolSupply (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (pool : List Sig) :=
  ∀ a ∈ pool, Available u bank (restrictRows f (observe a))
theorem availableB_sound {u} {f : Row → Row} {d a : Sig} {bank pool}
    (dom : ∀ r, bit (f r) d = true) (supplyB : poolSupply u f bank pool)
    (check : availableB u d pool a = true) : Available u bank (restrictRows f (observe a)) := by
  simp only [availableB,List.any_map,Function.comp_def,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at check
  rcases check with ((hz | ho) | ⟨v,hv,he⟩) | ⟨hu,v,hv,he⟩
  · exact Or.inr (Or.inl ⟨false,masked_zero dom hz⟩)
  · exact Or.inr (Or.inl ⟨true,masked_one dom ho⟩)
  · exact masked_eq dom he ▸ supplyB v hv
  · have h := avail_inv hu (masked_eq dom he ▸ supplyB v hv)
    rw [obs_neg] at h
    have e : inv (restrictRows f (inv (observe a))) = restrictRows f (observe a) := by
      funext r
      simp [inv,restrictRows]
    rwa [e] at h
def mk128 (hi lo : Nat) : Nat := hi * 2^64 + lo
def dup64 (x : Nat) : Nat := mk128 x x
def W (a : Nat) : Sig := BitVec.ofNat 128 a
def full : Nat := mk128 0xffffffffffffffff 0xffffffffffffffff
def xN : Nat → Nat
  | 0 => dup64 0xaaaaaaaaaaaaaaaa
  | 1 => dup64 0xcccccccccccccccc
  | 2 => dup64 0xf0f0f0f0f0f0f0f0
  | 3 => dup64 0xff00ff00ff00ff00
  | 4 => dup64 0xffff0000ffff0000
  | 5 => dup64 0xffffffff00000000
  | _ => mk128 0xffffffffffffffff 0
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W
  rw [BitVec.getLsbD_ofNat]
  simp [r.isLt]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext
  intro r
  rw [bit_bin,bit_W,bit_W,bit_W]
  by_cases h0 : o = 0
  · subst h0
    exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1
    exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb
    rw [nbeq h0,nbeq h1,nbeq h2,if_neg h0,if_neg h1,if_neg h2]
    change (Nat.xor b (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _ => rfl⟩
    simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _ => rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp [bin,h0,h1,h2]
theorem W_zero : W 0 = zero := rfl
theorem W_full : W full = one := by
  apply bit_ext
  intro r
  rw [bit_W,bit_one]
  revert r
  decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2^128) (hb : b < 2^128) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^128) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 128) && decide (e.2.2 < 128) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^128 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^128 := h.1
theorem BaseP.plain {T R} (h : BaseP T R) : plainWord (W T) = true := h.2.1
theorem BaseP.nodup {T R} (h : BaseP T R) : (rootsW R).Nodup := h.2.2.1
theorem BaseP.plainR {T R} (h : BaseP T R) : (rootsW R).all plainWord = true := h.2.2.2.1
theorem BaseP.ess {T R} (h : BaseP T R) : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := h.2.2.2.2.1
theorem BaseP.prop {T R} (h : BaseP T R) : proper (W T) := h.2.2.2.2.2
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rw [←hE] at hi
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [bit_W,bit_W]
      simpa using h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
      rw [bit_W,bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0
    simp [plainWord,this]
  · rw [List.all_eq_true]
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by simpa using pr i hi)
    simp [plainWord,this]
  · cases R with
    | nil => simp at hne
    | cons i R =>
      obtain ⟨r,s,hd,_⟩ := ess (W (xN i)) (by simp [rootsW])
      constructor
      · intro hh
        rw [hh,bit_zero,bit_zero] at hd
        exact hd rfl
      · intro hh
        rw [hh,bit_one,bit_one] at hd
        exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K+1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.prop b.plain b.plainR b.ess h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K+1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.nodup,rootsW,List.length_map] at this
  omega
def rowOf : List Nat → Nat → Nat → Nat
  | [],w,_ => w
  | v::vs,w,r => rowOf vs (w + ((r % 2) <<< v)) (r / 2)
def sliceChk (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  vs.all (fun v => R.contains v) &&
  (List.range 128).all (fun r => let q := rowOf vs w r
    Nat.blt q 128 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 128).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))
theorem mkSlice {u R T E R' G E' d L vs w} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk R T R' G d vs w = true) : SliceN u R T (d,L,vs) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',List.any_eq_true,Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have obs : restrictRows f (observe (W T)) = observe (W G) := by
    funext r
    change bit (f r) (W T) = bit r (W G)
    rw [fe,bit_W]
    exact (hr r.val r.isLt).2
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · refine Or.inr (Or.inl ⟨false,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · refine Or.inr (Or.inl ⟨true,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · have e : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [e]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · rw [obs]
    exact observe_proper b'.prop
  · rw [obs]
    exact hL
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d ||
    bif u then
      let dm := Nat.xor d m
      P.any (fun x => Nat.beq x m || Nat.beq x dm)
    else P.any (Nat.beq m)
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v::l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c::cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop :=
  ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) :
    RF f (Nat.land v d) = RF f v := by
  funext r
  have h := dom r
  rw [bit_W] at h
  rw [rf_apply,rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by
  funext r
  rw [rf_apply]
  exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by
  funext r
  exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) :
    RF f (Nat.xor d m) = inv (RF f m) := by
  funext r
  have h := dom r
  rw [bit_W] at h
  change RF f (Nat.xor d m) r = !(RF f m r)
  rw [rf_apply,rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [←rf_land dom v]
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,rf_zero]
        exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
        exact ⟨true,rfl⟩
    rw [cost,if_pos c]
    exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  unfold av at h
  simp only [Bool.or_eq_true] at h
  rw [←rf_land dom v]
  rcases h with (h | h) | h
  · rw [Nat.eq_of_beq_eq_true h,rf_zero]
    exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
    exact Or.inr (Or.inl ⟨true,rfl⟩)
  · cases u
    · rw [Bool.cond_false] at h
      obtain ⟨x, hx, he⟩ := List.any_eq_true.mp h
      rw [Nat.eq_of_beq_eq_true he]
      exact hP x hx
    · rw [Bool.cond_true] at h
      obtain ⟨x, hx, he⟩ := List.any_eq_true.mp h
      simp only [Bool.or_eq_true] at he
      rcases he with he | he
      · rw [←Nat.eq_of_beq_eq_true he]
        exact hP x hx
      · have e := hP x hx
        rw [Nat.eq_of_beq_eq_true he, rf_xor dom] at e
        have e' := avail_inv rfl e
        rwa [inv_inv'] at e'
theorem rf_nb (f : Row → Row) (o a b : Nat) : RF f (nb o a b) = comb o (RF f a) (RF f b) := by
  unfold RF
  rw [W_nb,obs_bin,restrict_comb]
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p+1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧
      ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e,he,heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by
    unfold RF
    rw [W_nb,heq,obs_bin,restrict_comb]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩ := comb_prime (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv => available_cons _ (hP v hv),?_,fun v hv => available_cons _ hv⟩
  rw [hn,e1]
  exact Or.inl (by simp)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p+cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p+1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next,h1,h2,h3,_⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next,h1,?_⟩
        intro v hv
        rw [cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]
          exact h3
    obtain ⟨next,h1,this⟩ := big
    obtain ⟨out,o1,o2⟩ := ih h1 this
    exact ⟨out,by rw [List.length_cons,show p+(cs.length+1) = p+1+cs.length by omega]; exact o1,o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def keepB (u : Bool) (d : Nat) (P : List Nat) (ka : Bool) (a : Nat) : Bool := bif ka then av u d P a else true
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  rest.all (av u c.1 c.2.2.2) && keepB u c.1 c.2.2.2 ka a && keepB u c.1 c.2.2.2 kb b &&
  (bif av u c.1 c.2.2.2 z then
    Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 (Nat.add (Nat.add (sumc c.1 rest) (cn c.1 z)) (Nat.add (keepC c.1 ka a) (keepC c.1 kb b))))
  else av u c.1 c.2.2.2 a && av u c.1 c.2.2.2 b &&
    Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 (Nat.add (Nat.add (sumc c.1 rest) (cn c.1 z)) (Nat.add (keepC c.1 ka a) (keepC c.1 kb b)))))
def same (u : Bool) (p : Nat × Nat) (v : Nat) : Bool :=
  bif u then Nat.testBit v p.1 == Nat.testBit v p.2 else !(Nat.testBit v p.1) || Nat.testBit v p.2
def sepEval (u : Bool) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  same u p z && (!ka || same u p a) && (!kb || same u p b) && rest.all (same u p)
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 128 && Nat.blt p.2 128 && T.testBit p.1 && !(T.testBit p.2)
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig :=
  W z :: kept ka (W a) (kept kb (W b) (rest.map W))
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => simp [sumc]
  | cons v l ih =>
    rw [List.map_cons,mass_cons]
    exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp [keepC,kept]
  · rw [kept,if_pos rfl,mass_cons]
    exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp [kidW,kept,List.map_map,Function.comp_def,RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩ := hc
  simp only [cutEval,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
      k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
    cases hz : av u c.1 c.2.2.2 (nb o a b)
    · rw [hz,cond_false,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at h4
      obtain ⟨next,n1,n2,n3,_⟩ := pay_nb o a b ho hr hP (av_ok dom hP h4.1.1) (av_ok dom hP h4.1.2)
      refine ⟨_,next,n1,n2,n3,?_⟩
      have := h4.2
      exact this
    · rw [hz,cond_true,Nat.blt_eq] at h4
      exact ⟨_,bank,hr,hP,av_ok dom hP hz,h4⟩
  obtain ⟨q,bank',r1,r2,r3,r4⟩ := key
  intro k' hk run
  have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
    rw [kid_map]
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact r3
    have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
      intro v hv
      cases kb
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
        exact av_ok dom r2 (h1 x hx)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact av_ok dom r2 h3
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
          exact av_ok dom r2 (h1 x hx)
    cases ka
    · exact kb' v hv
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact av_ok dom r2 h2
      · exact kb' v hv
  have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
  rw [kid_map,mass_cons] at bound
  have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
  have m2 := mass_keep dom kb b (rest.map (RF f))
  have m3 := sumc_ok dom rest
  have m4 := cn_ok dom (nb o a b)
  omega
theorem kid_mem {rest : List Nat} {a b z : Nat} {ka kb : Bool} {v : Sig} (hv : v ∈ kidW rest a b z ka kb) :
    ∃ x, v = W x ∧ (x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest) := by
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨z,rfl,Or.inl rfl⟩
  have low : ∀ v ∈ kept kb (W b) (rest.map W), ∃ x, v = W x ∧ ((kb = true ∧ x = b) ∨ x ∈ rest) := by
    intro v hv
    cases kb
    · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
      exact ⟨x,e.symm,Or.inr hx⟩
    · rcases List.mem_cons.mp hv with e | hv
      · exact ⟨b,e,Or.inl ⟨rfl,rfl⟩⟩
      · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
        exact ⟨x,e.symm,Or.inr hx⟩
  cases ka
  · obtain ⟨x,h1,h2⟩ := low v hv
    exact ⟨x,h1,Or.inr (Or.inr h2)⟩
  · rcases List.mem_cons.mp hv with e | hv
    · exact ⟨a,e,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · obtain ⟨x,h1,h2⟩ := low v hv
      exact ⟨x,h1,Or.inr (Or.inr h2)⟩
theorem sep_sound {u T k rest a b o ka kb p} (hT : sepOK T p = true)
    (h : sepEval u rest a b (nb o a b) ka kb p = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  simp only [sepOK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨p1,p2⟩,t1⟩,t2⟩ := hT
  simp only [sepEval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have all : ∀ v ∈ kidW rest a b (nb o a b) ka kb, ∃ x, v = W x ∧ same u p x = true := by
    intro v hv
    obtain ⟨x,rfl,hx⟩ := kid_mem hv
    refine ⟨x,rfl,?_⟩
    rcases hx with rfl | ⟨q,rfl⟩ | ⟨q,rfl⟩ | hx
    · exact h1
    · subst q; exact h2.resolve_left (by simp)
    · subst q; exact h3.resolve_left (by simp)
    · exact h4 x hx
  intro k' _ run
  cases u
  · obtain ⟨v,hv,hp,hn⟩ := mono_row_difference run rfl (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W]; exact t1) (by rw [bit_W]; exact t2)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    rw [bit_W] at hp hn
    simp only [same,cond_false,Bool.or_eq_true,Bool.not_eq_true'] at hx
    rcases hx with hx | hx
    · rw [hx] at hp; exact Bool.noConfusion hp
    · rw [hx] at hn; exact Bool.noConfusion hn
  · obtain ⟨v,hv,hne⟩ := live_row_difference run (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W,bit_W,t1,t2]; simp)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    apply hne
    rw [bit_W,bit_W]
    simpa only [same,cond_true,beq_iff_eq] using hx
def posOK (T : Nat) (pm : Nat × Nat) : Bool :=
  Nat.blt pm.1 128 && T.testBit pm.1 && Nat.beq pm.2 (Nat.shiftLeft 1 pm.1)
theorem testBit_land_shl1 (w p : Nat) : Nat.beq (Nat.land w (Nat.shiftLeft 1 p)) 0 = !(w.testBit p) := by
  have hsh : ∀ k, (Nat.shiftLeft 1 p).testBit k = decide (k = p) := by
    intro k
    have hs : (Nat.shiftLeft 1 p).testBit k = (decide (p ≤ k) && (1 : Nat).testBit (k - p)) := Nat.testBit_shiftLeft ..
    rw [hs]
    by_cases h : p ≤ k
    · simp only [h, decide_true, Bool.true_and]
      cases hk : k - p with
      | zero => simp [show k = p by omega]
      | succ m =>
        have hne : k ≠ p := by omega
        simp only [hne, decide_false]
        have : (1 : Nat) < 2 ^ (m + 1) := by
          have : 2 ≤ 2 ^ (m + 1) := Nat.le_self_pow (by omega) 2
          omega
        exact Nat.testBit_lt_two_pow this
    · have hne : k ≠ p := by omega
      simp [h, hne]
  cases hw : w.testBit p
  · suffices h0 : Nat.land w (Nat.shiftLeft 1 p) = 0 by rw [h0]; rfl
    apply Nat.eq_of_testBit_eq; intro k
    rw [tb_land, hsh, Nat.zero_testBit]
    by_cases hk : k = p
    · subst hk; simp [hw]
    · simp [hk]
  · suffices hne : Nat.land w (Nat.shiftLeft 1 p) ≠ 0 by
      cases he : Nat.beq (Nat.land w (Nat.shiftLeft 1 p)) 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true he) hne
    intro h0
    have := congrArg (fun x => x.testBit p) h0
    simp [tb_land, hsh, hw] at this
def sepStep (u : Bool) (pm acc w : Nat) : Nat :=
  bif u then Nat.land acc (bif Nat.beq (Nat.land w pm) 0 then Nat.xor full w else w)
  else bif Nat.beq (Nat.land w pm) 0 then acc else Nat.land acc w
def sepFold (u : Bool) (pm acc : Nat) : List Nat → Nat
  | [] => acc
  | w :: ws => bif Nat.beq acc 0 then 0 else sepFold u pm (sepStep u pm acc w) ws
def sepMask (u : Bool) (T : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (pm : Nat) : Nat :=
  let m0 := sepStep u pm (Nat.xor full T) z
  let m1 := bif ka then sepStep u pm m0 a else m0
  let m2 := bif kb then sepStep u pm m1 b else m1
  sepFold u pm m2 rest
def sepAuto (u : Bool) (T : Nat) (posRows : List (Nat × Nat)) (rest : List Nat) (a b z : Nat) (ka kb : Bool) : Bool :=
  posRows.any fun pm => !(Nat.beq (sepMask u T rest a b z ka kb pm.2) 0)
theorem full_testBit (n : Nat) : full.testBit n = decide (n < 128) := by
  by_cases h : n < 128
  · have : ∀ r : Fin 128, full.testBit r.val = true := by decide +kernel
    simp [h, this ⟨n, h⟩]
  · have hlt : full < 2 ^ 128 := by decide
    have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt h)))
    simp [h, this]
theorem sepStep_bit {p acc w n : Nat} {ub : Bool} (hn : n < 128)
    (h : (sepStep ub (Nat.shiftLeft 1 p) acc w).testBit n = true) : acc.testBit n = true ∧ same ub (p, n) w = true := by
  unfold sepStep at h
  rw [testBit_land_shl1] at h
  cases ub
  · simp only [Bool.cond_false] at h
    cases hw : w.testBit p
    · rw [hw, Bool.not_false, Bool.cond_true] at h
      exact ⟨h, by simp [same, hw]⟩
    · rw [hw, Bool.not_true, Bool.cond_false, tb_land, Bool.and_eq_true] at h
      exact ⟨h.1, by simp [same, h.2]⟩
  · simp only [Bool.cond_true, tb_land, Bool.and_eq_true] at h
    refine ⟨h.1, ?_⟩
    cases hw : w.testBit p
    · rw [hw, Bool.not_false, Bool.cond_true, tb_xor, full_testBit, decide_eq_true hn, Bool.true_xor, Bool.not_eq_true'] at h
      simp [same, hw, h.2]
    · rw [hw, Bool.not_true, Bool.cond_false] at h
      simp [same, hw, h.2]
theorem sepStep_le {ub : Bool} {pm acc w : Nat} (ha : acc < 2 ^ 128) : sepStep ub pm acc w < 2 ^ 128 := by
  unfold sepStep
  cases ub
  · cases Nat.beq (Nat.land w pm) 0
    · exact Nat.lt_of_le_of_lt Nat.and_le_left ha
    · exact ha
  · exact Nat.lt_of_le_of_lt Nat.and_le_left ha
theorem sepFold_lt {ub : Bool} {pm : Nat} (l : List Nat) (acc : Nat) (ha : acc < 2 ^ 128) :
    sepFold ub pm acc l < 2 ^ 128 := by
  induction l generalizing acc with
  | nil => exact ha
  | cons w l ih =>
    unfold sepFold
    cases Nat.beq acc 0
    · exact ih _ (sepStep_le ha)
    · exact Nat.two_pow_pos 128
theorem sepFold_bit {ub : Bool} {p n : Nat} (hn : n < 128) (l : List Nat) (acc : Nat)
    (h : (sepFold ub (Nat.shiftLeft 1 p) acc l).testBit n = true) :
    acc.testBit n = true ∧ l.all (same ub (p, n)) = true := by
  induction l generalizing acc with
  | nil => exact ⟨h, rfl⟩
  | cons w l ih =>
    unfold sepFold at h
    cases hz : Nat.beq acc 0
    · rw [hz, Bool.cond_false] at h
      obtain ⟨h1, h2⟩ := ih _ h
      obtain ⟨ha, hw⟩ := sepStep_bit hn h1
      exact ⟨ha, by simp [hw, h2]⟩
    · rw [hz, Bool.cond_true, Nat.zero_testBit] at h
      exact Bool.noConfusion h
theorem sepAuto_sound {u T posRows k rest a b o ka kb} (hTlt : T < 2 ^ 128)
    (hpos : posRows.all (posOK T) = true)
    (h : sepAuto u T posRows rest a b (nb o a b) ka kb = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨⟨p, pm⟩, hp, hne⟩ := List.any_eq_true.mp h
  have hp' := List.all_eq_true.mp hpos (p, pm) hp
  simp only [posOK, Bool.and_eq_true, Nat.blt_eq] at hp'
  obtain ⟨⟨hp1, hp2⟩, hpm⟩ := hp'
  have hpm_eq : pm = Nat.shiftLeft 1 p := Nat.eq_of_beq_eq_true hpm
  subst hpm_eq
  have hnz : sepMask u T rest a b (nb o a b) ka kb (Nat.shiftLeft 1 p) ≠ 0 := by
    intro hz; rw [hz, Nat.beq_refl] at hne; exact Bool.noConfusion hne
  have hex : ∃ n, (sepMask u T rest a b (nb o a b) ka kb (Nat.shiftLeft 1 p)).testBit n = true := by
    by_contra hnone
    apply hnz
    apply Nat.eq_of_testBit_eq; intro n
    rw [Nat.zero_testBit]
    cases hb : (sepMask u T rest a b (nb o a b) ka kb (Nat.shiftLeft 1 p)).testBit n
    · rfl
    · exact False.elim (hnone ⟨n, hb⟩)
  obtain ⟨n, hn_bit⟩ := hex
  have hlt_m : sepMask u T rest a b (nb o a b) ka kb (Nat.shiftLeft 1 p) < 2 ^ 128 := by
    unfold sepMask
    have h0 : Nat.xor full T < 2 ^ 128 := Nat.xor_lt_two_pow (by decide) hTlt
    let m0 := sepStep u (Nat.shiftLeft 1 p) (Nat.xor full T) (nb o a b)
    have h1 : m0 < 2 ^ 128 := sepStep_le h0
    let m1 := bif ka then sepStep u (Nat.shiftLeft 1 p) m0 a else m0
    have h2 : m1 < 2 ^ 128 := by cases ka <;> [exact h1; exact sepStep_le h1]
    let m2 := bif kb then sepStep u (Nat.shiftLeft 1 p) m1 b else m1
    have h3 : m2 < 2 ^ 128 := by cases kb <;> [exact h2; exact sepStep_le h2]
    exact sepFold_lt rest m2 h3
  have hn64 : n < 128 := by
    by_contra hge
    have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt_m (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)))
    rw [this] at hn_bit; exact Bool.noConfusion hn_bit
  unfold sepMask at hn_bit
  obtain ⟨hm2, hrest⟩ := sepFold_bit hn64 rest _ hn_bit
  have ⟨hm1, hb_ok⟩ : (bif ka then sepStep u (Nat.shiftLeft 1 p) (sepStep u (Nat.shiftLeft 1 p) (Nat.xor full T) (nb o a b)) a else sepStep u (Nat.shiftLeft 1 p) (Nat.xor full T) (nb o a b)).testBit n = true ∧ (!kb || same u (p, n) b) = true := by
    cases kb
    · exact ⟨hm2, by simp⟩
    · obtain ⟨h1, h2⟩ := sepStep_bit hn64 hm2; exact ⟨h1, by simp [h2]⟩
  have ⟨hm0, ha_ok⟩ : (sepStep u (Nat.shiftLeft 1 p) (Nat.xor full T) (nb o a b)).testBit n = true ∧ (!ka || same u (p, n) a) = true := by
    cases ka
    · exact ⟨hm1, by simp⟩
    · obtain ⟨h1, h2⟩ := sepStep_bit hn64 hm1; exact ⟨h1, by simp [h2]⟩
  obtain ⟨hxt, hz_ok⟩ := sepStep_bit hn64 hm0
  rw [tb_xor, full_testBit, decide_eq_true hn64, Bool.true_xor, Bool.not_eq_true'] at hxt
  have hsepOK : sepOK T (p, n) = true := by simp [sepOK, Nat.blt_eq, hp1, hn64, hp2, hxt]
  have hsepEv : sepEval u rest a b (nb o a b) ka kb (p, n) = true := by
    simp [sepEval, hz_ok, ha_ok, hb_ok, hrest]
  exact sep_sound hsepOK hsepEv
def sepPair (u : Bool) (T : Nat) (posRows : List (Nat × Nat)) (rest : List Nat) : List (Nat × Nat × Nat) :=
  posRows.filterMap fun pm =>
    let m := sepFold u pm.2 (Nat.xor full T) rest
    bif Nat.beq m 0 then none else some (pm.1, pm.2, m)
def sepFast (u : Bool) (pm m a b z : Nat) (ka kb : Bool) : Bool :=
  let m0 := sepStep u pm m z
  bif Nat.beq m0 0 then false else
    let m1 := bif ka then sepStep u pm m0 a else m0
    bif Nat.beq m1 0 then false else
      let m2 := bif kb then sepStep u pm m1 b else m1
      !(Nat.beq m2 0)
theorem sepFast_sound {u T posRows k rest a b o ka kb} (hTlt : T < 2 ^ 128)
    (hpos : posRows.all (posOK T) = true)
    (h : (sepPair u T posRows rest).any (fun r => sepFast u r.2.1 r.2.2 a b (nb o a b) ka kb) = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨⟨p, pm, m⟩, hmem, hf⟩ := List.any_eq_true.mp h
  simp only [sepPair, List.mem_filterMap] at hmem
  obtain ⟨⟨p', pm'⟩, hp', hfm⟩ := hmem
  cases hm0 : Nat.beq (sepFold u pm' (Nat.xor full T) rest) 0
  · rw [hm0, Bool.cond_false] at hfm
    have heq := Option.some.inj hfm
    have hp_eq : p' = p := (Prod.mk.inj heq).1
    have hpm_eq1 : pm' = pm := (Prod.mk.inj (Prod.mk.inj heq).2).1
    have hm_eq : sepFold u pm' (Nat.xor full T) rest = m := (Prod.mk.inj (Prod.mk.inj heq).2).2
    subst hp_eq; subst hpm_eq1; subst hm_eq
    have hp_ok := List.all_eq_true.mp hpos (p', pm') hp'
    simp only [posOK, Bool.and_eq_true, Nat.blt_eq] at hp_ok
    obtain ⟨⟨hp1, hp2⟩, hpm_eq⟩ := hp_ok
    have hpm_sh := Nat.eq_of_beq_eq_true hpm_eq
    subst hpm_sh
    dsimp only [sepFast] at hf
    cases h0z : Nat.beq (sepStep u (Nat.shiftLeft 1 p') (sepFold u (Nat.shiftLeft 1 p') (Nat.xor full T) rest) (nb o a b)) 0
    · rw [h0z, Bool.cond_false] at hf
      cases h1z : Nat.beq (bif ka then sepStep u (Nat.shiftLeft 1 p') (sepStep u (Nat.shiftLeft 1 p') (sepFold u (Nat.shiftLeft 1 p') (Nat.xor full T) rest) (nb o a b)) a else sepStep u (Nat.shiftLeft 1 p') (sepFold u (Nat.shiftLeft 1 p') (Nat.xor full T) rest) (nb o a b)) 0
      · rw [h1z, Bool.cond_false] at hf
        let mBase := sepFold u (Nat.shiftLeft 1 p') (Nat.xor full T) rest
        let m0 := sepStep u (Nat.shiftLeft 1 p') mBase (nb o a b)
        let m1 := bif ka then sepStep u (Nat.shiftLeft 1 p') m0 a else m0
        let m2 := bif kb then sepStep u (Nat.shiftLeft 1 p') m1 b else m1
        have hnz : m2 ≠ 0 := by intro hz; change !(Nat.beq m2 0) = true at hf; rw [hz, Nat.beq_refl] at hf; exact Bool.noConfusion hf
        have hex : ∃ n, m2.testBit n = true := by
          by_contra hnone; apply hnz; apply Nat.eq_of_testBit_eq; intro n
          rw [Nat.zero_testBit]
          cases hb : m2.testBit n
          · rfl
          · exact False.elim (hnone ⟨n, hb⟩)
        obtain ⟨n, hn_bit⟩ := hex
        have hlt_m : m2 < 2 ^ 128 := by
          have hb0 : Nat.xor full T < 2 ^ 128 := Nat.xor_lt_two_pow (by decide) hTlt
          have hb1 : mBase < 2 ^ 128 := sepFold_lt rest _ hb0
          have hb2 : m0 < 2 ^ 128 := sepStep_le hb1
          have hb3 : m1 < 2 ^ 128 := by cases ka <;> [exact hb2; exact sepStep_le hb2]
          cases kb <;> [exact hb3; exact sepStep_le hb3]
        have hn128 : n < 128 := by
          by_contra hge
          have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt_m (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)))
          rw [this] at hn_bit; exact Bool.noConfusion hn_bit
        have ⟨hm1, hb_ok⟩ : m1.testBit n = true ∧ (!kb || same u (p', n) b) = true := by
          cases kb
          · exact ⟨hn_bit, by simp⟩
          · obtain ⟨h1, h2⟩ := sepStep_bit hn128 hn_bit; exact ⟨h1, by simp [h2]⟩
        have ⟨hm0, ha_ok⟩ : m0.testBit n = true ∧ (!ka || same u (p', n) a) = true := by
          cases ka
          · exact ⟨hm1, by simp⟩
          · obtain ⟨h1, h2⟩ := sepStep_bit hn128 hm1; exact ⟨h1, by simp [h2]⟩
        obtain ⟨hmB, hz_ok⟩ := sepStep_bit hn128 hm0
        obtain ⟨hxt, hrest⟩ := sepFold_bit hn128 rest _ hmB
        rw [tb_xor, full_testBit, decide_eq_true hn128, Bool.true_xor, Bool.not_eq_true'] at hxt
        have hsepOK : sepOK T (p', n) = true := by simp [sepOK, Nat.blt_eq, hp1, hn128, hp2, hxt]
        have hsepEv : sepEval u rest a b (nb o a b) ka kb (p', n) = true := by
          simp [sepEval, hz_ok, ha_ok, hb_ok, hrest]
        exact sep_sound hsepOK hsepEv
      · rw [h1z, Bool.cond_true] at hf; cases hf
    · rw [h0z, Bool.cond_true] at hf; cases hf
  · rw [hm0, Bool.cond_true] at hfm; cases hfm
abbrev PCutV := CutV × Nat × Bool × Bool × Nat × Nat
def prepCuts (u : Bool) (shCuts : List CutV) (rest : List Nat) (a b : Nat) : List PCutV :=
  shCuts.filterMap fun c =>
    bif rest.all (av u c.1 c.2.2.2) then
      some (c, sumc c.1 rest, av u c.1 c.2.2.2 a, av u c.1 c.2.2.2 b, cn c.1 a, cn c.1 b)
    else none
def pCutEval (u : Bool) (k z : Nat) (ka kb : Bool) (pc : PCutV) : Bool :=
  let c := pc.1
  let sr := pc.2.1
  let ava := pc.2.2.1
  let avb := pc.2.2.2.1
  let ca := pc.2.2.2.2.1
  let cb := pc.2.2.2.2.2
  (!ka || ava) && (!kb || avb) &&
  (bif av u c.1 c.2.2.2 z then
    Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 (Nat.add (Nat.add sr (cn c.1 z)) (Nat.add (bif ka then ca else 0) (bif kb then cb else 0))))
  else ava && avb &&
    Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 (Nat.add (Nat.add sr (cn c.1 z)) (Nat.add (bif ka then ca else 0) (bif kb then cb else 0)))))
theorem pCutEval_sound {u k rest a b z ka kb} {shCuts : List CutV}
    (h : (prepCuts u shCuts rest a b).any (pCutEval u k z ka kb) = true) :
    ∃ c ∈ shCuts, cutEval u k rest a b z ka kb c = true := by
  obtain ⟨pc, hmem, hpe⟩ := List.any_eq_true.mp h
  simp only [prepCuts, List.mem_filterMap] at hmem
  obtain ⟨c, hc, hfm⟩ := hmem
  cases hall : rest.all (av u c.1 c.2.2.2)
  · rw [hall, Bool.cond_false] at hfm; cases hfm
  · rw [hall, Bool.cond_true] at hfm
    have heq := Option.some.inj hfm
    subst heq
    refine ⟨c, hc, ?_⟩
    unfold cutEval
    rw [hall, Bool.true_and]
    dsimp only [pCutEval] at hpe
    have hka : keepB u c.1 c.2.2.2 ka a = (!ka || av u c.1 c.2.2.2 a) := by cases ka <;> rfl
    have hkb : keepB u c.1 c.2.2.2 kb b = (!kb || av u c.1 c.2.2.2 b) := by cases kb <;> rfl
    have hca : keepC c.1 ka a = (bif ka then cn c.1 a else 0) := by cases ka <;> rfl
    have hcb : keepC c.1 kb b = (bif kb then cn c.1 b else 0) := by cases kb <;> rfl
    rw [hka, hkb, hca, hcb]
    exact hpe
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
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    exact ⟨T,rfl,hp,hn⟩
  · rintro v p n ⟨rfl,hp,hn⟩
    exact ⟨by simp,hp,hn⟩
  · rintro v w p n ⟨rfl,_⟩ ⟨rfl,_⟩
    rfl
  · rintro v p n p' n' ⟨rfl,hp,_⟩ ⟨_,_,hn⟩
    exact ⟨rfl,hp,hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d=0 ∨ d=1) (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n
    split <;> split <;> assumption
  refine ⟨⟨own,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    obtain ⟨v,hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_,Or.inr ⟨?_,rfl⟩⟩
      rw [show v = z from e] at hv
      exact hv
    · exact ⟨v,Or.inl ⟨hm,hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm,hv⟩ | ⟨hv,rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm),(H.valid hv).2⟩
    · obtain ⟨_,hp,hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
  · intro v w p n h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,rfl⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [←H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [←H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,e1⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,e2⟩
    · exact Or.inl ⟨vU,H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw,?_⟩
      by_cases h : d=0
      · rw [if_pos h] at e2 ⊢
        exact e2
      · rw [if_neg h] at e1 ⊢
        exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card=k+1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,_⟩ := run
    exact kwLeaf T
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,_,_,hab,hfresh,tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight
      omega
    have hb : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight le1
      omega
    have eq : (insert (bin d a b) U).card=k+1 := by
      rw [Finset.card_insert_of_notMem fresh]
      omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d=0 ∨ d=1 := by
      rcases hd with h | ⟨h,_⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 128 && Nat.blt n 128 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
def findW (l : List Nat) (p n : Nat) : Nat := (l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n))).getD 0
def kwOK (T : Nat) (q : KwD) : Bool :=
  T.testBit q.1 && T.testBit q.2.2.2.1 && T.testBit q.2.2.2.2.2 && !(T.testBit q.2.1) && !(T.testBit q.2.2.1) && !(T.testBit q.2.2.2.2.1)
def kwList (l : List Nat) (q : KwD) : Bool :=
  let a := findW l q.1 q.2.2.1
  let b := findW l q.1 q.2.2.2.2.1
  only l q.1 q.2.2.1 a && only l q.2.2.2.1 q.2.1 a &&
  (bif Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1 then !(Nat.testBit a q.1 && !(Nat.testBit a q.2.1))
   else only l q.1 q.2.2.2.2.1 b && only l q.2.2.2.2.2 q.2.1 b && !(Nat.beq a b))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 128) (hn : n < 128), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
  simp only [only,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨hp,hn⟩,hl⟩ := h
  refine ⟨hp,hn,?_⟩
  obtain ⟨v,hv⟩ := H.total ⟨p,hp⟩ ⟨n,hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm,h1,h2⟩ := H.valid hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv
    exact hv
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^128) (q : KwD)
    (hT : kwOK T q = true) (h : kwList l q = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd,List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd,List.length_map]; omega)
  simp only [kwOK,Bool.and_eq_true,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩ := hT
  simp only [kwList,Bool.and_eq_true] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  obtain ⟨hp,hna,o1⟩ := only_own H h1 t1 t5
  obtain ⟨hpa,hn,o2⟩ := only_own H h2 t2 t4
  have own := H.rect o1 o2
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc,cond_false] at h3
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h3
    obtain ⟨⟨h4,h5⟩,h6⟩ := h3
    obtain ⟨_,hnb,o3⟩ := only_own H h4 t1 t6
    obtain ⟨hpb,_,o4⟩ := only_own H h5 t3 t4
    have own' := H.rect o3 o4
    have ee := H.unique own own'
    have mem : ∀ {a : Nat}, W a ∈ (l.map W).toFinset → ∃ x ∈ l, W x = W a := by
      intro a ha
      obtain ⟨x,hx,e⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact ⟨x,hx,e⟩
    have fw : ∀ p n, findW l p n < 2^128 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 128
      | some x => exact lt x (List.mem_of_find?_eq_some hf)
    have := W_inj (fw _ _) (fw _ _) ee
    rw [this,Nat.beq_refl] at h6
    exact Bool.noConfusion h6
  · rw [hc,cond_true] at h3
    have v := (H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at h3
    exact Bool.noConfusion h3
def KWIndep (S : Finset Sig) (T : Sig) (P : Finset Sig) : Prop :=
  ∃ own : Sig → Row → Row → Prop,
    (∀ v p n, own v p n → v ∈ P ∧ bit p v = true ∧ bit n v = false) ∧
    (∀ v w p n, own v p n → own w p n → v = w) ∧
    (∀ v p n p' n', own v p n → own v p' n' → own v p n') ∧
    (∀ v ∈ P, ∀ p n, bit p T = true → bit n T = false →
      bit p v = true → bit n v = false →
      (∀ u ∈ S, u ≠ v → ¬(bit p u = true ∧ bit n u = false)) → own v p n)
def KWCover (m : Nat) (S : Finset Sig) (T : Sig) : Prop :=
  ∃ col : Sig → Fin m, ∀ c : Fin m, KWIndep S T (S.filter fun v => col v = c)
theorem kwIndep_singleton (S : Finset Sig) (T a : Sig) : KWIndep S T {a} := by
  refine ⟨fun v p n => v = a ∧ bit p a = true ∧ bit n a = false, ?_, ?_, ?_, ?_⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨by simp, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn'⟩; exact ⟨rfl, hp, hn'⟩
  · intro v hv p n _ _ hp hn _; rw [Finset.mem_singleton.mp hv] at *; exact ⟨rfl, hp, hn⟩
private lemma mono_bin_no_sep {d : Nat} (d01 : d = 0 ∨ d = 1) {a b : Sig} {p n : Row}
    (ha : ¬(bit p a = true ∧ bit n a = false)) (hb : ¬(bit p b = true ∧ bit n b = false)) :
    ¬(bit p (bin d a b) = true ∧ bit n (bin d a b) = false) := by
  rw [bit_bin, bit_bin]
  rcases d01 with rfl | rfl <;>
    cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
private lemma kwIndep_drop {T a b : Sig} {U P : Finset Sig} {d : Nat} (d01 : d = 0 ∨ d = 1)
    (haP : a ∉ P) (hbP : b ∉ P)
    (h : KWIndep (insert (bin d a b) U) T P) :
    KWIndep (insert a (insert b U)) T P := by
  obtain ⟨own, hval, huniq, hrect, hcov⟩ := h
  refine ⟨own, hval, huniq, hrect, ?_⟩
  intro v hv p n hpT hnT hpv hnv honly
  apply hcov v hv p n hpT hnT hpv hnv
  intro u hu huv
  rcases Finset.mem_insert.mp hu with rfl | huU
  · apply mono_bin_no_sep d01
    · exact honly a (by simp) (fun h => haP (h ▸ hv))
    · exact honly b (by simp) (fun h => hbP (h ▸ hv))
  · exact honly u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huU)) huv
private lemma kwIndep_subset {S P Q : Finset Sig} {T : Sig} (hQP : Q ⊆ P) (h : KWIndep S T P) : KWIndep S T Q := by
  obtain ⟨own, hval, huniq, hrect, hcov⟩ := h
  refine ⟨fun v p n => v ∈ Q ∧ own v p n, ?_, ?_, ?_, ?_⟩
  · rintro v p n ⟨hvQ, ho⟩; exact ⟨hvQ, (hval v p n ho).2⟩
  · rintro v w p n ⟨_, ho1⟩ ⟨_, ho2⟩; exact huniq v w p n ho1 ho2
  · rintro v p n p' n' ⟨hvQ, ho1⟩ ⟨_, ho2⟩; exact ⟨hvQ, hrect v p n p' n' ho1 ho2⟩
  · intro v hvQ p n hpT hnT hpv hnv honly; exact ⟨hvQ, hcov v (hQP hvQ) p n hpT hnT hpv hnv honly⟩
private lemma kwIndep_fork2 {T a b : Sig} {U P' : Finset Sig} {d k : Nat} (d01 : d = 0 ∨ d = 1)
    (hab : a ≠ b) (haU : a ∉ U) (hbU : b ∉ U)
    (hP' : P' ⊆ insert (bin d a b) U) (hzP' : bin d a b ∈ P')
    (tail : Live false T k (insert (bin d a b) U))
    (h : KWIndep (insert (bin d a b) U) T P') :
    KWIndep (insert a (insert b U)) T (insert a (insert b (P'.erase (bin d a b)))) := by
  classical
  obtain ⟨own', hval', huniq', hrect', hcov'⟩ := h
  have hPU : P'.erase (bin d a b) ⊆ U := by
    intro v hv; obtain ⟨hnz, hvP⟩ := Finset.mem_erase.mp hv
    exact (Finset.mem_insert.mp (hP' hvP)).resolve_left hnz
  let pick : Row → Row → Sig := fun p n => if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)
  have pick_not : ∀ p n, pick p n ∉ P'.erase (bin d a b) := by
    intro p n hm; have := hPU hm; simp only [pick] at this
    split at this <;> split at this <;> contradiction
  let own : Sig → Row → Row → Prop := fun v p n =>
    (v ∈ P'.erase (bin d a b) ∧ own' v p n) ∨ (own' (bin d a b) p n ∧ v = pick p n)
  refine ⟨own, ?_, ?_, ?_, ?_⟩
  · intro v p n ho
    rcases ho with ⟨hv, ho⟩ | ⟨ho, rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv), (hval' v p n ho).2⟩
    · obtain ⟨_, hpz, hnz⟩ := hval' (bin d a b) p n ho
      rw [bit_bin] at hpz hnz
      refine ⟨by simp only [pick]; split <;> split <;> simp, ?_⟩
      simp only [pick]
      rcases d01 with rfl | rfl <;>
        cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;>
        simp [pa, na, pb, nb'] at hpz hnz ⊢
  · intro v w p n h1 h2
    rcases h1 with ⟨hv, ho1⟩ | ⟨ho1, rfl⟩ <;> rcases h2 with ⟨hw, ho2⟩ | ⟨ho2, rfl⟩
    · exact huniq' v w p n ho1 ho2
    · exact absurd (huniq' v (bin d a b) p n ho1 ho2 ▸ hv) (Finset.notMem_erase (bin d a b) P')
    · exact absurd (huniq' (bin d a b) w p n ho1 ho2 ▸ hw) (Finset.notMem_erase (bin d a b) P')
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨hv, ho1⟩ | ⟨ho1, e1⟩ <;> rcases h2 with ⟨hw, ho2⟩ | ⟨ho2, e2⟩
    · exact Or.inl ⟨hv, hrect' v p n p' n' ho1 ho2⟩
    · exact absurd (e2 ▸ hv) (pick_not p' n')
    · exact absurd (e1 ▸ hw) (pick_not p n)
    · refine Or.inr ⟨hrect' (bin d a b) p n p' n' ho1 ho2, ?_⟩
      simp only [pick] at e1 e2 ⊢
      by_cases hd0 : d = 0
      · rw [if_pos hd0] at e2 ⊢; exact e2
      · rw [if_neg hd0] at e1 ⊢; exact e1
  · intro v hv p n hpT hnT hpv hnv honly
    rcases Finset.mem_insert.mp hv with hva | hv1
    · subst v; have hnoU : ∀ u ∈ U, ¬(bit p u = true ∧ bit n u = false) := fun u hu =>
        honly u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)) (fun h => haU (h ▸ hu))
      obtain ⟨w, hw, hpw, hnw⟩ := mono_row_difference tail rfl hpT hnT
      have hwz : w = bin d a b := (Finset.mem_insert.mp hw).resolve_right (fun hu => hnoU w hu ⟨hpw, hnw⟩)
      subst hwz
      have hoz : own' (bin d a b) p n := hcov' (bin d a b) hzP' p n hpT hnT hpw hnw
        (fun u hu huz => hnoU u ((Finset.mem_insert.mp hu).resolve_left huz))
      refine Or.inr ⟨hoz, ?_⟩
      simp only [pick]; rcases d01 with rfl | rfl <;> simp [hpv, hnv]
    · rcases Finset.mem_insert.mp hv1 with hvb | hv2
      · subst v; have hnoU : ∀ u ∈ U, ¬(bit p u = true ∧ bit n u = false) := fun u hu =>
          honly u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)) (fun h => hbU (h ▸ hu))
        have hnoa : ¬(bit p a = true ∧ bit n a = false) := honly a (by simp) hab
        obtain ⟨w, hw, hpw, hnw⟩ := mono_row_difference tail rfl hpT hnT
        have hwz : w = bin d a b := (Finset.mem_insert.mp hw).resolve_right (fun hu => hnoU w hu ⟨hpw, hnw⟩)
        subst hwz
        have hoz : own' (bin d a b) p n := hcov' (bin d a b) hzP' p n hpT hnT hpw hnw
          (fun u hu huz => hnoU u ((Finset.mem_insert.mp hu).resolve_left huz))
        refine Or.inr ⟨hoz, ?_⟩
        rw [bit_bin] at hpw hnw
        simp only [pick]
        rcases d01 with rfl | rfl <;>
          cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;>
          simp [pa, na, pb, nb'] at hpw hnw hnoa ⊢
      · refine Or.inl ⟨hv2, ?_⟩
        have hvU : v ∈ U := hPU hv2
        apply hcov' v (Finset.mem_of_mem_erase hv2) p n hpT hnT hpv hnv
        intro u hu huv
        rcases Finset.mem_insert.mp hu with rfl | huU
        · exact mono_bin_no_sep d01 (honly a (by simp) (fun h => haU (h ▸ hvU))) (honly b (by simp) (fun h => hbU (h ▸ hvU)))
        · exact honly u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huU)) huv
private lemma kwIndep_fork1 {T a b : Sig} {U P' : Finset Sig} {d k : Nat} (d01 : d = 0 ∨ d = 1)
    (hab : a ≠ b) (hbU : b ∉ U)
    (hP' : P' ⊆ insert (bin d a b) U) (hzP' : bin d a b ∈ P')
    (tail : Live false T k (insert (bin d a b) U))
    (h : KWIndep (insert (bin d a b) U) T P') :
    KWIndep (insert a (insert b U)) T (insert b ((P'.erase (bin d a b)).erase a)) := by
  classical
  obtain ⟨own', hval', huniq', hrect', hcov'⟩ := h
  let Q := (P'.erase (bin d a b)).erase a
  have hQU : Q ⊆ U := by
    intro v hv
    obtain ⟨hnz, hvP⟩ := Finset.mem_erase.mp (Finset.mem_of_mem_erase hv)
    exact (Finset.mem_insert.mp (hP' hvP)).resolve_left hnz
  have hbQ : b ∉ Q := fun hb => hbU (hQU hb)
  let pickB : Row → Row → Prop := fun p n => if d = 0 then bit n a = true else bit p a = false
  let own : Sig → Row → Row → Prop := fun v p n =>
    (v ∈ Q ∧ own' v p n) ∨ (own' (bin d a b) p n ∧ v = b ∧ pickB p n)
  refine ⟨own, ?_, ?_, ?_, ?_⟩
  · intro v p n ho
    rcases ho with ⟨hv, ho⟩ | ⟨ho, hveq, hpb⟩
    · exact ⟨Finset.mem_insert_of_mem hv, (hval' v p n ho).2⟩
    · subst v
      obtain ⟨_, hpz, hnz⟩ := hval' (bin d a b) p n ho
      rw [bit_bin] at hpz hnz
      refine ⟨Finset.mem_insert_self _ _, ?_⟩
      simp only [pickB] at hpb
      rcases d01 with h0 | h1
      · rw [h0] at hpz hnz hpb
        cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;>
          simp [pa, na, pb, nb'] at hpz hnz hpb ⊢
      · rw [h1] at hpz hnz hpb
        cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;>
          simp [pa, na, pb, nb'] at hpz hnz hpb ⊢
  · intro v w p n h1 h2
    rcases h1 with ⟨hv, ho1⟩ | ⟨ho1, hv, _⟩ <;> rcases h2 with ⟨hw, ho2⟩ | ⟨ho2, hw, _⟩
    · exact huniq' v w p n ho1 ho2
    · have hv' : v ∈ P'.erase (bin d a b) := Finset.mem_of_mem_erase hv
      rw [huniq' v (bin d a b) p n ho1 ho2] at hv'; exact absurd hv' (Finset.notMem_erase (bin d a b) P')
    · have hw' : w ∈ P'.erase (bin d a b) := Finset.mem_of_mem_erase hw
      rw [←huniq' (bin d a b) w p n ho1 ho2] at hw'; exact absurd hw' (Finset.notMem_erase (bin d a b) P')
    · rw [hv, hw]
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨hv, ho1⟩ | ⟨ho1, e1, hpb1⟩ <;> rcases h2 with ⟨hw, ho2⟩ | ⟨ho2, e2, hpb2⟩
    · exact Or.inl ⟨hv, hrect' v p n p' n' ho1 ho2⟩
    · exact absurd (e2 ▸ hv) hbQ
    · exact absurd (e1 ▸ hw) hbQ
    · refine Or.inr ⟨hrect' (bin d a b) p n p' n' ho1 ho2, e1, ?_⟩
      simp only [pickB] at hpb1 hpb2 ⊢
      by_cases hd0 : d = 0
      · rw [if_pos hd0] at hpb2 ⊢; exact hpb2
      · rw [if_neg hd0] at hpb1 ⊢; exact hpb1
  · intro v hv p n hpT hnT hpv hnv honly
    rcases Finset.mem_insert.mp hv with hvb | hvQ
    · subst v; have hnoU : ∀ u ∈ U, ¬(bit p u = true ∧ bit n u = false) := fun u hu =>
        honly u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)) (fun h => hbU (h ▸ hu))
      have hnoa : ¬(bit p a = true ∧ bit n a = false) := honly a (by simp) hab
      obtain ⟨w, hw, hpw, hnw⟩ := mono_row_difference tail rfl hpT hnT
      have hwz : w = bin d a b := (Finset.mem_insert.mp hw).resolve_right (fun hu => hnoU w hu ⟨hpw, hnw⟩)
      subst hwz
      have hoz : own' (bin d a b) p n := hcov' (bin d a b) hzP' p n hpT hnT hpw hnw
        (fun u hu huz => hnoU u ((Finset.mem_insert.mp hu).resolve_left huz))
      refine Or.inr ⟨hoz, rfl, ?_⟩
      rw [bit_bin] at hpw hnw
      simp only [pickB]
      rcases d01 with rfl | rfl <;>
        cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;>
        simp [pa, na, pb, nb'] at hpw hnw hnoa ⊢
    · refine Or.inl ⟨hvQ, ?_⟩
      have hvU : v ∈ U := hQU hvQ
      have hva : v ≠ a := (Finset.mem_erase.mp hvQ).1
      apply hcov' v (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hvQ)) p n hpT hnT hpv hnv
      intro u hu huv
      rcases Finset.mem_insert.mp hu with rfl | huU
      · exact mono_bin_no_sep d01 (honly a (by simp) hva.symm) (honly b (by simp) (fun h => hbU (h ▸ hvU)))
      · exact honly u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huU)) huv
theorem kwCover_live {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) :
    KWCover (k + 2 - S.card) S T := by
  classical
  induction run using Live.ind with
  | stop hp =>
    refine ⟨fun _ => ⟨0, by simp⟩, fun c => ?_⟩
    have hc0 : c.val = 0 := by have := c.isLt; simp at this; omega
    have hfilt : ({T} : Finset Sig).filter (fun _ => (⟨0, by simp⟩ : Fin (0 + 2 - ({T} : Finset Sig).card)) = c) = {T} := by
      ext v; simp [Fin.ext_iff, hc0]
    rw [hfilt]; exact kwIndep_singleton {T} T T
  | @binary k U a b d hd ha hb hab hfresh tail ih =>
    have hzU : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have d01 : d = 0 ∨ d = 1 := by rcases hd with h | ⟨h, _⟩; omega; exact Bool.noConfusion h
    have hcard' : (insert (bin d a b) U).card = U.card + 1 := Finset.card_insert_of_notMem hzU
    have hsz : (insert (bin d a b) U).card ≤ k + 1 := live_size tail
    obtain ⟨col', hcol'⟩ := ih
    have hm'_eq : k + 2 - (insert (bin d a b) U).card = k + 1 - U.card := by omega
    by_cases haU : a ∈ U <;> by_cases hbU : b ∈ U
    · have hS : insert a (insert b U) = U := by rw [Finset.insert_eq_of_mem hbU, Finset.insert_eq_of_mem haU]
      have hcardS : (insert a (insert b U)).card = U.card := by rw [hS]
      let col : Sig → Fin ((k + 1) + 2 - (insert a (insert b U)).card) := fun v =>
        if v = a then ⟨k + 2 - (insert (bin d a b) U).card, by omega⟩
        else if v = b then ⟨k + 2 - (insert (bin d a b) U).card + 1, by omega⟩
        else ⟨(col' v).val, by have := (col' v).isLt; omega⟩
      refine ⟨col, fun c => ?_⟩
      by_cases hca : c.val = k + 2 - (insert (bin d a b) U).card
      · have hfilt : (insert a (insert b U)).filter (fun v => col v = c) = {a} := by
          ext v; simp only [Finset.mem_filter, Finset.mem_singleton, col, Fin.ext_iff, hca]
          constructor
          · rintro ⟨_, hv⟩; split_ifs at hv with h1 h2
            · exact h1
            · dsimp at hv; omega
            · dsimp at hv; have := (col' v).isLt; omega
          · rintro rfl; simp
        rw [hfilt]; exact kwIndep_singleton _ T a
      · by_cases hcb : c.val = k + 2 - (insert (bin d a b) U).card + 1
        · have hfilt : (insert a (insert b U)).filter (fun v => col v = c) = {b} := by
            ext v; simp only [Finset.mem_filter, Finset.mem_singleton, col, Fin.ext_iff, hcb]
            constructor
            · rintro ⟨_, hv⟩; split_ifs at hv with h1 h2
              · dsimp at hv; omega
              · exact h2
              · dsimp at hv; have := (col' v).isLt; omega
            · rintro rfl; simp [hab.symm]
          rw [hfilt]; exact kwIndep_singleton _ T b
        · have hclt : c.val < k + 2 - (insert (bin d a b) U).card := by have := c.isLt; omega
          let c' : Fin (k + 2 - (insert (bin d a b) U).card) := ⟨c.val, hclt⟩
          let P := (insert a (insert b U)).filter (fun v => col v = c)
          have hPsub : P ⊆ (insert (bin d a b) U).filter (fun v => col' v = c') := by
            intro v hv; simp only [P, Finset.mem_filter, col, Fin.ext_iff, c'] at hv ⊢
            obtain ⟨hvS, hvcol⟩ := hv
            have hva : v ≠ a := by rintro rfl; simp at hvcol; exact hca hvcol.symm
            have hvb : v ≠ b := by rintro rfl; simp [hab.symm] at hvcol; exact hcb hvcol.symm
            simp only [hva, hvb, ↓reduceIte] at hvcol
            exact ⟨Finset.mem_insert_of_mem (hS ▸ hvS), hvcol⟩
          have haP : a ∉ P := by intro hm; simp only [P, Finset.mem_filter, col, ↓reduceIte, Fin.ext_iff] at hm; exact hca hm.2.symm
          have hbP : b ∉ P := by intro hm; simp only [P, Finset.mem_filter, col, hab.symm, ↓reduceIte, Fin.ext_iff] at hm; exact hcb hm.2.symm
          exact kwIndep_drop d01 haP hbP (kwIndep_subset hPsub (hcol' c'))
    · have hcardS : (insert a (insert b U)).card = U.card + 1 := by
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem haU), Finset.card_insert_of_notMem hbU]
      let col : Sig → Fin ((k + 1) + 2 - (insert a (insert b U)).card) := fun v =>
        if v = a then ⟨k + 2 - (insert (bin d a b) U).card, by omega⟩
        else if v = b then ⟨(col' (bin d a b)).val, by have := (col' (bin d a b)).isLt; omega⟩
        else ⟨(col' v).val, by have := (col' v).isLt; omega⟩
      refine ⟨col, fun c => ?_⟩
      by_cases hca : c.val = k + 2 - (insert (bin d a b) U).card
      · have hfilt : (insert a (insert b U)).filter (fun v => col v = c) = {a} := by
          ext v; simp only [Finset.mem_filter, Finset.mem_singleton, col, Fin.ext_iff, hca]
          constructor
          · rintro ⟨_, hv⟩; split_ifs at hv with h1 h2
            · exact h1
            · dsimp at hv; have := (col' (bin d a b)).isLt; omega
            · dsimp at hv; have := (col' v).isLt; omega
          · rintro rfl; simp
        rw [hfilt]; exact kwIndep_singleton _ T a
      · have hclt : c.val < k + 2 - (insert (bin d a b) U).card := by have := c.isLt; omega
        let c' : Fin (k + 2 - (insert (bin d a b) U).card) := ⟨c.val, hclt⟩
        by_cases hcz : col' (bin d a b) = c'
        · have hczv : (col' (bin d a b)).val = c.val := Fin.ext_iff.mp hcz
          have hfilt : (insert a (insert b U)).filter (fun v => col v = c) =
              insert b ((((insert (bin d a b) U).filter (fun v => col' v = c')).erase (bin d a b)).erase a) := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, col, Fin.ext_iff, c']
            constructor
            · rintro ⟨hvS, hvcol⟩
              by_cases hva : v = a
              · subst hva; simp at hvcol; exact absurd hvcol.symm hca
              · by_cases hvb : v = b
                · exact Or.inl hvb
                · simp only [hva, hvb, ↓reduceIte] at hvcol
                  have hvU : v ∈ U := by rcases hvS with rfl | rfl | h; exact absurd rfl hva; exact absurd rfl hvb; exact h
                  exact Or.inr ⟨hva, fun h => hzU (h ▸ hvU), Or.inr hvU, hvcol⟩
            · rintro (rfl | ⟨hva, hvz, hv', hvcol⟩)
              · exact ⟨Or.inr (Or.inl rfl), by simp [hab.symm, hczv]⟩
              · have hvU : v ∈ U := hv'.resolve_left hvz
                have hvb : v ≠ b := fun h => hbU (h ▸ hvU)
                exact ⟨Or.inr (Or.inr hvU), by simp [hva, hvb, hvcol]⟩
          rw [hfilt]
          exact kwIndep_fork1 d01 hab hbU (Finset.filter_subset _ _) (Finset.mem_filter.mpr ⟨by simp, hcz⟩) tail (hcol' c')
        · let P := (insert a (insert b U)).filter (fun v => col v = c)
          have hPsub : P ⊆ (insert (bin d a b) U).filter (fun v => col' v = c') := by
            intro v hv; simp only [P, Finset.mem_filter, col, Fin.ext_iff, c'] at hv ⊢
            obtain ⟨hvS, hvcol⟩ := hv
            have hva : v ≠ a := by rintro rfl; simp at hvcol; exact hca hvcol.symm
            have hvb : v ≠ b := by rintro rfl; simp [hab.symm] at hvcol; exact hcz (Fin.ext hvcol)
            simp only [hva, hvb, ↓reduceIte] at hvcol
            have hvU : v ∈ U := by rcases Finset.mem_insert.mp hvS with rfl | h; exact absurd rfl hva; exact (Finset.mem_insert.mp h).resolve_left hvb
            exact ⟨Finset.mem_insert_of_mem hvU, hvcol⟩
          have haP : a ∉ P := by intro hm; simp only [P, Finset.mem_filter, col, ↓reduceIte, Fin.ext_iff] at hm; exact hca hm.2.symm
          have hbP : b ∉ P := by intro hm; simp only [P, Finset.mem_filter, col, hab.symm, ↓reduceIte, Fin.ext_iff] at hm; exact hcz (Fin.ext hm.2)
          exact kwIndep_drop d01 haP hbP (kwIndep_subset hPsub (hcol' c'))
    · have hcomm : bin d a b = bin d b a := by rcases d01 with rfl | rfl <;> simp [bin, BitVec.and_comm, BitVec.or_comm]
      have hcardS : (insert a (insert b U)).card = U.card + 1 := by
        rw [Finset.insert_eq_of_mem hbU, Finset.card_insert_of_notMem haU]
      let col : Sig → Fin ((k + 1) + 2 - (insert a (insert b U)).card) := fun v =>
        if v = b then ⟨k + 2 - (insert (bin d a b) U).card, by omega⟩
        else if v = a then ⟨(col' (bin d a b)).val, by have := (col' (bin d a b)).isLt; omega⟩
        else ⟨(col' v).val, by have := (col' v).isLt; omega⟩
      refine ⟨col, fun c => ?_⟩
      by_cases hcb : c.val = k + 2 - (insert (bin d a b) U).card
      · have hfilt : (insert a (insert b U)).filter (fun v => col v = c) = {b} := by
          ext v; simp only [Finset.mem_filter, Finset.mem_singleton, col, Fin.ext_iff, hcb]
          constructor
          · rintro ⟨_, hv⟩; split_ifs at hv with h1 h2
            · exact h1
            · dsimp at hv; have := (col' (bin d a b)).isLt; omega
            · dsimp at hv; have := (col' v).isLt; omega
          · rintro rfl; simp
        rw [hfilt]; exact kwIndep_singleton _ T b
      · have hclt : c.val < k + 2 - (insert (bin d a b) U).card := by have := c.isLt; omega
        let c' : Fin (k + 2 - (insert (bin d a b) U).card) := ⟨c.val, hclt⟩
        by_cases hcz : col' (bin d a b) = c'
        · have hczv : (col' (bin d a b)).val = c.val := Fin.ext_iff.mp hcz
          have hfilt : (insert a (insert b U)).filter (fun v => col v = c) =
              insert a ((((insert (bin d a b) U).filter (fun v => col' v = c')).erase (bin d a b)).erase b) := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, col, Fin.ext_iff, c']
            constructor
            · rintro ⟨hvS, hvcol⟩
              by_cases hvb : v = b
              · subst hvb; simp at hvcol; exact absurd hvcol.symm hcb
              · by_cases hva : v = a
                · exact Or.inl hva
                · simp only [hvb, hva, ↓reduceIte] at hvcol
                  have hvU : v ∈ U := by rcases hvS with rfl | rfl | h; exact absurd rfl hva; exact absurd rfl hvb; exact h
                  exact Or.inr ⟨hvb, fun h => hzU (h ▸ hvU), Or.inr hvU, hvcol⟩
            · rintro (rfl | ⟨hvb, hvz, hv', hvcol⟩)
              · exact ⟨Or.inl rfl, by simp [hab, hczv]⟩
              · have hvU : v ∈ U := hv'.resolve_left hvz
                have hva : v ≠ a := fun h => haU (h ▸ hvU)
                exact ⟨Or.inr (Or.inr hvU), by simp [hvb, hva, hvcol]⟩
          rw [hfilt, Finset.insert_comm a b U]
          have hmem' : bin d b a ∈ (insert (bin d b a) U).filter (fun v => col' v = c') := by
            rw [←hcomm]; exact Finset.mem_filter.mpr ⟨by simp, hcz⟩
          have htail' : Live false T k (insert (bin d b a) U) := by rw [←hcomm]; exact tail
          have hcc' : KWIndep (insert (bin d b a) U) T ((insert (bin d b a) U).filter (fun v => col' v = c')) := by
            rw [←hcomm]; exact hcol' c'
          have h1 := kwIndep_fork1 d01 hab.symm haU (Finset.filter_subset _ _) hmem' htail' hcc'
          rw [←hcomm] at h1; exact h1
        · let P := (insert a (insert b U)).filter (fun v => col v = c)
          have hPsub : P ⊆ (insert (bin d a b) U).filter (fun v => col' v = c') := by
            intro v hv; simp only [P, Finset.mem_filter, col, Fin.ext_iff, c'] at hv ⊢
            obtain ⟨hvS, hvcol⟩ := hv
            have hvb : v ≠ b := by rintro rfl; simp at hvcol; exact hcb hvcol.symm
            have hva : v ≠ a := by rintro rfl; simp [hab] at hvcol; exact hcz (Fin.ext hvcol)
            simp only [hvb, hva, ↓reduceIte] at hvcol
            have hvU : v ∈ U := by rcases Finset.mem_insert.mp hvS with rfl | h; exact absurd rfl hva; exact (Finset.mem_insert.mp h).resolve_left hvb
            exact ⟨Finset.mem_insert_of_mem hvU, hvcol⟩
          have hbP : b ∉ P := by intro hm; simp only [P, Finset.mem_filter, col, ↓reduceIte, Fin.ext_iff] at hm; exact hcb hm.2.symm
          have haP : a ∉ P := by intro hm; simp only [P, Finset.mem_filter, col, hab, ↓reduceIte, Fin.ext_iff] at hm; exact hcz (Fin.ext hm.2)
          exact kwIndep_drop d01 haP hbP (kwIndep_subset hPsub (hcol' c'))
    · have hcardS : (insert a (insert b U)).card = U.card + 2 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, haU]), Finset.card_insert_of_notMem hbU]
      let col : Sig → Fin ((k + 1) + 2 - (insert a (insert b U)).card) := fun v =>
        if v = a ∨ v = b then ⟨(col' (bin d a b)).val, by have := (col' (bin d a b)).isLt; omega⟩
        else ⟨(col' v).val, by have := (col' v).isLt; omega⟩
      refine ⟨col, fun c => ?_⟩
      let c' : Fin (k + 2 - (insert (bin d a b) U).card) := ⟨c.val, by have := c.isLt; omega⟩
      by_cases hcz : col' (bin d a b) = c'
      · have hczv : (col' (bin d a b)).val = c.val := Fin.ext_iff.mp hcz
        have hfilt : (insert a (insert b U)).filter (fun v => col v = c) =
            insert a (insert b (((insert (bin d a b) U).filter (fun v => col' v = c')).erase (bin d a b))) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, col, Fin.ext_iff, c']
          constructor
          · rintro ⟨hvS, hvcol⟩
            by_cases hva : v = a
            · exact Or.inl hva
            · by_cases hvb : v = b
              · exact Or.inr (Or.inl hvb)
              · simp only [hva, hvb, or_self, ↓reduceIte] at hvcol
                have hvU : v ∈ U := by rcases hvS with rfl | rfl | h; exact absurd rfl hva; exact absurd rfl hvb; exact h
                exact Or.inr (Or.inr ⟨fun h => hzU (h ▸ hvU), Or.inr hvU, hvcol⟩)
          · rintro (rfl | rfl | ⟨hvz, hv', hvcol⟩)
            · exact ⟨Or.inl rfl, by simp [hczv]⟩
            · exact ⟨Or.inr (Or.inl rfl), by simp [hczv]⟩
            · have hvU : v ∈ U := hv'.resolve_left hvz
              have hva : v ≠ a := fun h => haU (h ▸ hvU)
              have hvb : v ≠ b := fun h => hbU (h ▸ hvU)
              exact ⟨Or.inr (Or.inr hvU), by simp [hva, hvb, hvcol]⟩
        rw [hfilt]
        exact kwIndep_fork2 d01 hab haU hbU (Finset.filter_subset _ _) (Finset.mem_filter.mpr ⟨by simp, hcz⟩) tail (hcol' c')
      · let P := (insert a (insert b U)).filter (fun v => col v = c)
        have haP : a ∉ P := by intro hm; simp only [P, Finset.mem_filter, col, true_or, ↓reduceIte, Fin.ext_iff] at hm; exact hcz (Fin.ext hm.2)
        have hbP : b ∉ P := by intro hm; simp only [P, Finset.mem_filter, col, or_true, ↓reduceIte, Fin.ext_iff] at hm; exact hcz (Fin.ext hm.2)
        have hPU : P ⊆ U := by
          intro v hv; have hvS := (Finset.mem_filter.mp hv).1
          exact ((Finset.mem_insert.mp hvS).resolve_left (fun h => haP (h ▸ hv)) |> Finset.mem_insert.mp).resolve_left (fun h => hbP (h ▸ hv))
        have hPsub : P ⊆ (insert (bin d a b) U).filter (fun v => col' v = c') := by
          intro v hv
          have hvU := hPU hv
          have hva : v ≠ a := fun h => haU (h ▸ hvU)
          have hvb : v ≠ b := fun h => hbU (h ▸ hvU)
          have hvcol := (Finset.mem_filter.mp hv).2
          simp only [col, hva, hvb, or_self, ↓reduceIte, Fin.ext_iff] at hvcol
          exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hvU, Fin.ext hvcol⟩
        exact kwIndep_drop d01 haP hbP (kwIndep_subset hPsub (hcol' c'))
def kwEdgeF (l : List Nat) (q : KwD) : Option (Nat × Nat) :=
  let a := findW l q.1 q.2.2.1
  let b := findW l q.1 q.2.2.2.2.1
  bif only l q.1 q.2.2.1 a && only l q.2.2.2.1 q.2.1 a &&
      only l q.1 q.2.2.2.2.1 b && only l q.2.2.2.2.2 q.2.1 b && !(Nat.beq a b) then
    some (a, b)
  else none
private lemma only_in_live {l : List Nat} {T k p n a : Nat}
    (run : Live false (W T) k (l.map W).toFinset)
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 128) (hn : n < 128), W a ∈ (l.map W).toFinset ∧
      bit ⟨p, hp⟩ (W a) = true ∧ bit ⟨n, hn⟩ (W a) = false ∧
      ∀ u ∈ (l.map W).toFinset, u ≠ W a → ¬(bit ⟨p, hp⟩ u = true ∧ bit ⟨n, hn⟩ u = false) := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  obtain ⟨v, hv, hpv, hnv⟩ := mono_row_difference run rfl (r := ⟨p, hp⟩) (s := ⟨n, hn⟩)
    (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  rw [bit_W] at hpv hnv
  have hxa : x = a := by
    rcases hl x hx with (h | h) | h
    · rw [h] at hpv; exact Bool.noConfusion hpv
    · rw [h] at hnv; exact Bool.noConfusion hnv
    · exact Nat.eq_of_beq_eq_true h
  subst hxa
  refine ⟨hp, hn, hv, by rw [bit_W]; exact hpv, by rw [bit_W]; exact hnv, ?_⟩
  intro u hu hne ⟨hpu, hnu⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
  rw [bit_W] at hpu hnu
  rcases hl y hy with (h | h) | h
  · rw [h] at hpu; exact Bool.noConfusion hpu
  · rw [h] at hnu; exact Bool.noConfusion hnu
  · exact hne (by rw [Nat.eq_of_beq_eq_true h])
private lemma kwEdgeF_diff {T k m : Nat} {l : List Nat} (lt : ∀ x ∈ l, x < 2^128)
    (run : Live false (W T) k (l.map W).toFinset)
    {col : Sig → Fin m} (hcol : ∀ c : Fin m, KWIndep (l.map W).toFinset (W T) ((l.map W).toFinset.filter fun v => col v = c))
    {q : KwD} (hT : kwOK T q = true) {a b : Nat} (he : kwEdgeF l q = some (a, b)) :
    col (W a) ≠ col (W b) := by
  simp only [kwOK, Bool.and_eq_true, Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  dsimp only [kwEdgeF] at he
  cases hchk : (only l q.1 q.2.2.1 (findW l q.1 q.2.2.1) && only l q.2.2.2.1 q.2.1 (findW l q.1 q.2.2.1) &&
      only l q.1 q.2.2.2.2.1 (findW l q.1 q.2.2.2.2.1) && only l q.2.2.2.2.2 q.2.1 (findW l q.1 q.2.2.2.2.1) &&
      !(Nat.beq (findW l q.1 q.2.2.1) (findW l q.1 q.2.2.2.2.1)))
  · rw [hchk, Bool.cond_false] at he; cases he
  · rw [hchk, Bool.cond_true] at he
    have ha_eq : a = findW l q.1 q.2.2.1 := (Prod.mk.inj (Option.some.inj he)).1.symm
    have hb_eq : b = findW l q.1 q.2.2.2.2.1 := (Prod.mk.inj (Option.some.inj he)).2.symm
    subst ha_eq; subst hb_eq
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hne⟩ := hchk
    obtain ⟨hp, hna, haM, hpa1, hna1, ho1⟩ := only_in_live run h1 t1 t5
    obtain ⟨hpa, hn, _, hpa2, hna2, ho2⟩ := only_in_live run h2 t2 t4
    obtain ⟨_, hnb, hbM, hpb1, hnb1, ho3⟩ := only_in_live run h3 t1 t6
    obtain ⟨hpb, _, _, hpb2, hnb2, ho4⟩ := only_in_live run h4 t3 t4
    intro hceq
    let c := col (W (findW l q.1 q.2.2.1))
    obtain ⟨own, _, huniq, hrect, hcov⟩ := hcol c
    have haP : W (findW l q.1 q.2.2.1) ∈ (l.map W).toFinset.filter (fun v => col v = c) := Finset.mem_filter.mpr ⟨haM, rfl⟩
    have hbP : W (findW l q.1 q.2.2.2.2.1) ∈ (l.map W).toFinset.filter (fun v => col v = c) := Finset.mem_filter.mpr ⟨hbM, hceq.symm⟩
    have oa1 := hcov _ haP ⟨q.1, hp⟩ ⟨q.2.2.1, hna⟩ (by rw [bit_W]; exact t1) (by rw [bit_W]; exact t5) hpa1 hna1 ho1
    have oa2 := hcov _ haP ⟨q.2.2.2.1, hpa⟩ ⟨q.2.1, hn⟩ (by rw [bit_W]; exact t2) (by rw [bit_W]; exact t4) hpa2 hna2 ho2
    have oa := hrect _ _ _ _ _ oa1 oa2
    have ob1 := hcov _ hbP ⟨q.1, hp⟩ ⟨q.2.2.2.2.1, hnb⟩ (by rw [bit_W]; exact t1) (by rw [bit_W]; exact t6) hpb1 hnb1 ho3
    have ob2 := hcov _ hbP ⟨q.2.2.2.2.2, hpb⟩ ⟨q.2.1, hn⟩ (by rw [bit_W]; exact t3) (by rw [bit_W]; exact t4) hpb2 hnb2 ho4
    have ob := hrect _ _ _ _ _ ob1 ob2
    have hW := huniq _ _ _ _ oa ob
    have fw : ∀ p n, findW l p n < 2^128 := by
      intro p n; unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 128
      | some x => exact lt x (List.mem_of_find?_eq_some hf)
    have heq := W_inj (fw _ _) (fw _ _) hW
    rw [heq, Nat.beq_refl] at hne; exact Bool.noConfusion hne
def kwK3 (kwAt : Nat → KwD) (l : List Nat) (e0 e1 e2 : Nat) : Bool :=
  match kwEdgeF l (kwAt e0), kwEdgeF l (kwAt e1), kwEdgeF l (kwAt e2) with
  | some (a, b), some (b', c), some (c', a') =>
    Nat.beq b b' && Nat.beq c c' && Nat.beq a a'
  | _, _, _ => false
theorem kwK3_sound {T k : Nat} {kwAt : Nat → KwD} {l : List Nat}
    (nd : (l.map W).Nodup) (size : l.length = k) (lt : ∀ x ∈ l, x < 2^128)
    {e0 e1 e2 : Nat} (h0 : kwOK T (kwAt e0) = true) (h1 : kwOK T (kwAt e1) = true) (h2 : kwOK T (kwAt e2) = true)
    (h : kwK3 kwAt l e0 e1 e2 = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have hcard : (l.map W).toFinset.card = k := by rw [List.toFinset_card_of_nodup nd, List.length_map, size]
  have hle : k' + 2 - (l.map W).toFinset.card ≤ 2 := by omega
  obtain ⟨col, hcol⟩ := kwCover_live run
  unfold kwK3 at h
  cases r0 : kwEdgeF l (kwAt e0) with
  | none => rw [r0] at h; cases h
  | some p0 =>
    cases r1 : kwEdgeF l (kwAt e1) with
    | none => rw [r0, r1] at h; cases h
    | some p1 =>
      cases r2 : kwEdgeF l (kwAt e2) with
      | none => rw [r0, r1, r2] at h; cases h
      | some p2 =>
        rw [r0, r1, r2] at h
        simp only [Bool.and_eq_true] at h
        have d0 := kwEdgeF_diff lt run hcol h0 r0
        have d1 := kwEdgeF_diff lt run hcol h1 r1
        have d2 := kwEdgeF_diff lt run hcol h2 r2
        rw [←Nat.eq_of_beq_eq_true h.1.1] at d1
        rw [←Nat.eq_of_beq_eq_true h.1.2, ←Nat.eq_of_beq_eq_true h.2] at d2
        have c0 := (col (W p0.1)).isLt; have c1 := (col (W p0.2)).isLt; have c2 := (col (W p1.2)).isLt
        have n0 : (col (W p0.1)).val ≠ (col (W p0.2)).val := fun e => d0 (Fin.ext e)
        have n1 : (col (W p0.2)).val ≠ (col (W p1.2)).val := fun e => d1 (Fin.ext e)
        have n2 : (col (W p1.2)).val ≠ (col (W p0.1)).val := fun e => d2 (Fin.ext e)
        omega
def kwK4 (kwAt : Nat → KwD) (l : List Nat) (e0 e1 e2 e3 e4 e5 : Nat) : Bool :=
  match kwEdgeF l (kwAt e0), kwEdgeF l (kwAt e1), kwEdgeF l (kwAt e2),
        kwEdgeF l (kwAt e3), kwEdgeF l (kwAt e4), kwEdgeF l (kwAt e5) with
  | some (a, b), some (a1, c), some (a2, d), some (b1, c1), some (b2, d1), some (c2, d2) =>
    Nat.beq a a1 && Nat.beq a a2 && Nat.beq b b1 && Nat.beq b b2 && Nat.beq c c1 && Nat.beq c c2 && Nat.beq d d1 && Nat.beq d d2
  | _, _, _, _, _, _ => false
theorem kwK4_sound {T k : Nat} {kwAt : Nat → KwD} {l : List Nat}
    (nd : (l.map W).Nodup) (size : l.length + 1 = k) (lt : ∀ x ∈ l, x < 2^128)
    {e0 e1 e2 e3 e4 e5 : Nat}
    (h0 : kwOK T (kwAt e0) = true) (h1 : kwOK T (kwAt e1) = true) (h2 : kwOK T (kwAt e2) = true)
    (h3 : kwOK T (kwAt e3) = true) (h4 : kwOK T (kwAt e4) = true) (h5 : kwOK T (kwAt e5) = true)
    (h : kwK4 kwAt l e0 e1 e2 e3 e4 e5 = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have hcard : (l.map W).toFinset.card + 1 = k := by rw [List.toFinset_card_of_nodup nd, List.length_map, size]
  have hle : k' + 2 - (l.map W).toFinset.card ≤ 3 := by omega
  obtain ⟨col, hcol⟩ := kwCover_live run
  unfold kwK4 at h
  cases r0 : kwEdgeF l (kwAt e0) with
  | none => rw [r0] at h; cases h
  | some p0 =>
  cases r1 : kwEdgeF l (kwAt e1) with
  | none => rw [r0, r1] at h; cases h
  | some p1 =>
  cases r2 : kwEdgeF l (kwAt e2) with
  | none => rw [r0, r1, r2] at h; cases h
  | some p2 =>
  cases r3 : kwEdgeF l (kwAt e3) with
  | none => rw [r0, r1, r2, r3] at h; cases h
  | some p3 =>
  cases r4 : kwEdgeF l (kwAt e4) with
  | none => rw [r0, r1, r2, r3, r4] at h; cases h
  | some p4 =>
  cases r5 : kwEdgeF l (kwAt e5) with
  | none => rw [r0, r1, r2, r3, r4, r5] at h; cases h
  | some p5 =>
    rw [r0, r1, r2, r3, r4, r5] at h
    simp only [Bool.and_eq_true] at h
    have d0 := kwEdgeF_diff lt run hcol h0 r0
    have d1 := kwEdgeF_diff lt run hcol h1 r1
    have d2 := kwEdgeF_diff lt run hcol h2 r2
    have d3 := kwEdgeF_diff lt run hcol h3 r3
    have d4 := kwEdgeF_diff lt run hcol h4 r4
    have d5 := kwEdgeF_diff lt run hcol h5 r5
    rw [←Nat.eq_of_beq_eq_true h.1.1.1.1.1.1.1] at d1
    rw [←Nat.eq_of_beq_eq_true h.1.1.1.1.1.1.2] at d2
    rw [←Nat.eq_of_beq_eq_true h.1.1.1.1.1.2, ←Nat.eq_of_beq_eq_true h.1.1.1.2] at d3
    rw [←Nat.eq_of_beq_eq_true h.1.1.1.1.2, ←Nat.eq_of_beq_eq_true h.1.2] at d4
    rw [←Nat.eq_of_beq_eq_true h.1.1.2, ←Nat.eq_of_beq_eq_true h.2] at d5
    have ca := (col (W p0.1)).isLt; have cb := (col (W p0.2)).isLt
    have cc := (col (W p1.2)).isLt; have cd := (col (W p2.2)).isLt
    have nab : (col (W p0.1)).val ≠ (col (W p0.2)).val := fun e => d0 (Fin.ext e)
    have nac : (col (W p0.1)).val ≠ (col (W p1.2)).val := fun e => d1 (Fin.ext e)
    have nad : (col (W p0.1)).val ≠ (col (W p2.2)).val := fun e => d2 (Fin.ext e)
    have nbc : (col (W p0.2)).val ≠ (col (W p1.2)).val := fun e => d3 (Fin.ext e)
    have nbd : (col (W p0.2)).val ≠ (col (W p2.2)).val := fun e => d4 (Fin.ext e)
    have ncd : (col (W p1.2)).val ≠ (col (W p2.2)).val := fun e => d5 (Fin.ext e)
    omega
def KWOwnU (S : Finset Sig) (T : Sig) (pol : Sig → Bool) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = pol v ∧ bit n v = !(pol v)) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
def KWRoomsU (S : Finset Sig) (T : Sig) : Prop :=
  ∃ pol owns, KWOwnU S T pol owns
def uPolA (d : Nat) (pz : Bool) : Bool := if d = 3 then !pz else pz
def uPolB (d : Nat) (pz : Bool) : Bool := if d = 2 then !pz else pz
def uPickA (d : Nat) (pz : Bool) (a : Sig) (p n : Row) : Prop :=
  if d = 0 then (if pz then bit n a = false else bit p a = false)
  else if d = 1 then (if pz then bit p a = true else bit n a = true)
  else if d = 2 then (if pz then bit n a = false else bit p a = false)
  else (if pz then bit n a = true else bit p a = true)
private lemma uPickA_valid {d : Nat} (hd : d < 4) (pz : Bool) (a b : Sig) (p n : Row)
    (hpz : bit p (bin d a b) = pz) (hnz : bit n (bin d a b) = !pz) :
    (uPickA d pz a p n → bit p a = uPolA d pz ∧ bit n a = !(uPolA d pz)) ∧
    (¬uPickA d pz a p n → bit p b = uPolB d pz ∧ bit n b = !(uPolB d pz)) := by
  rw [bit_bin] at hpz hnz
  have h4 : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases h4 with rfl | rfl | rfl | rfl <;>
    cases pz <;> cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;>
    simp [uPickA, uPolA, uPolB, pa, na, pb, nb'] at hpz hnz ⊢
private lemma uPickA_rect {d : Nat} (pz : Bool) (a : Sig) (p n p' n' : Row) :
    (uPickA d pz a p n → uPickA d pz a p' n' → uPickA d pz a p n') ∧
    (¬uPickA d pz a p n → ¬uPickA d pz a p' n' → ¬uPickA d pz a p n') := by
  unfold uPickA
  split_ifs <;> exact ⟨fun h1 h2 => by assumption, fun h1 h2 => by assumption⟩
theorem kwLeafU (T : Sig) : KWRoomsU {T} T := by
  refine ⟨fun _ => true, fun v p n => v = T ∧ bit p T = true ∧ bit n T = false, ?_, ?_, ?_, ?_⟩
  · intro p n hp hn; exact ⟨T, rfl, hp, hn⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨by simp, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn'⟩; exact ⟨rfl, hp, hn'⟩
theorem kwForkU {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : d < 4)
    (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U) (hz : bin d a b ∉ U)
    (H : KWRoomsU (insert (bin d a b) U) T) : KWRoomsU (insert a (insert b U)) T := by
  classical
  obtain ⟨pol', own', htot', hval', huniq', hrect'⟩ := H
  let z := bin d a b
  let pz := pol' z
  let pol : Sig → Bool := fun v => if v = a then uPolA d pz else if v = b then uPolB d pz else pol' v
  let own : Sig → Row → Row → Prop := fun v p n =>
    (v ∈ U ∧ own' v p n) ∨
    (own' z p n ∧ ((v = a ∧ uPickA d pz a p n) ∨ (v = b ∧ ¬uPickA d pz a p n)))
  refine ⟨pol, own, ?_, ?_, ?_, ?_⟩
  · intro p n hp hn
    obtain ⟨v, hv⟩ := htot' p n hp hn
    rcases Finset.mem_insert.mp (hval' v p n hv).1 with rfl | hvU
    · by_cases hpa : uPickA d pz a p n
      · exact ⟨a, Or.inr ⟨hv, Or.inl ⟨rfl, hpa⟩⟩⟩
      · exact ⟨b, Or.inr ⟨hv, Or.inr ⟨rfl, hpa⟩⟩⟩
    · exact ⟨v, Or.inl ⟨hvU, hv⟩⟩
  · intro v p n ho
    rcases ho with ⟨hvU, ho⟩ | ⟨ho, ⟨hveq, hpa⟩ | ⟨hveq, hpa⟩⟩
    · have hva : v ≠ a := fun h => ha (h ▸ hvU)
      have hvb : v ≠ b := fun h => hb (h ▸ hvU)
      obtain ⟨_, hpv, hnv⟩ := hval' v p n ho
      exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvU), by simp [pol, hva, hvb, hpv, hnv]⟩
    · subst v
      obtain ⟨_, hpz, hnz⟩ := hval' z p n ho
      have hv := (uPickA_valid hd pz a b p n hpz hnz).1 hpa
      exact ⟨by simp, by simp [pol, hv.1, hv.2]⟩
    · subst v
      obtain ⟨_, hpz, hnz⟩ := hval' z p n ho
      have hv := (uPickA_valid hd pz a b p n hpz hnz).2 hpa
      exact ⟨by simp, by simp [pol, hab.symm, hv.1, hv.2]⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨hvU, ho1⟩ | ⟨ho1, ⟨hv, hpa1⟩ | ⟨hv, hpa1⟩⟩ <;>
      rcases h2 with ⟨hwU, ho2⟩ | ⟨ho2, ⟨hw, hpa2⟩ | ⟨hw, hpa2⟩⟩
    · exact huniq' v w p n ho1 ho2
    · have e := huniq' v z p n ho1 ho2; rw [e] at hvU; exact absurd hvU hz
    · have e := huniq' v z p n ho1 ho2; rw [e] at hvU; exact absurd hvU hz
    · have e := huniq' z w p n ho1 ho2; rw [←e] at hwU; exact absurd hwU hz
    · rw [hv, hw]
    · exact absurd hpa1 hpa2
    · have e := huniq' z w p n ho1 ho2; rw [←e] at hwU; exact absurd hwU hz
    · exact absurd hpa2 hpa1
    · rw [hv, hw]
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨hvU, ho1⟩ | ⟨ho1, ⟨e1, hpa1⟩ | ⟨e1, hpa1⟩⟩ <;>
      rcases h2 with ⟨hwU, ho2⟩ | ⟨ho2, ⟨e2, hpa2⟩ | ⟨e2, hpa2⟩⟩
    · exact Or.inl ⟨hvU, hrect' v p n p' n' ho1 ho2⟩
    · exact absurd (e2 ▸ hvU) ha
    · exact absurd (e2 ▸ hvU) hb
    · exact absurd (e1 ▸ hwU) ha
    · exact Or.inr ⟨hrect' z p n p' n' ho1 ho2, Or.inl ⟨e1, (uPickA_rect pz a p n p' n').1 hpa1 hpa2⟩⟩
    · exact absurd (e1.symm.trans e2) hab
    · exact absurd (e1 ▸ hwU) hb
    · exact absurd (e1.symm.trans e2) hab.symm
    · exact Or.inr ⟨hrect' z p n p' n' ho1 ho2, Or.inr ⟨e1, (uPickA_rect pz a p n p' n').2 hpa1 hpa2⟩⟩
theorem kwTightU {T : Sig} {k : Nat} {S : Finset Sig} (run : Live true T k S) (tight : S.card = k + 1) :
    KWRoomsU S T := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, _⟩ := run
    exact kwLeafU T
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
    have hd4 : d < 4 := by rcases hd with h | ⟨_, h⟩ <;> omega
    exact kwForkU hd4 hab ha hb fresh (ih tail eq)
def KWSplitU (S : Finset Sig) (T : Sig) : Prop :=
  ∃ (A : Finset Sig) (g : Sig), A ⊆ S ∧ KWRoomsU A g ∧
    ∃ (pol0 : Sig → Bool) (own0 : Sig → Row → Row → Prop),
      (∀ v p n, own0 v p n → v ∈ S \ A ∧ bit p v = pol0 v ∧ bit n v = !(pol0 v)) ∧
      (∀ v w p n, own0 v p n → own0 w p n → v = w) ∧
      (∀ v p n p' n', own0 v p n → own0 v p' n' → own0 v p n') ∧
      (∀ p n, bit p T = true → bit n T = false → (∃ v, own0 v p n) ∨ bit p g ≠ bit n g)
private lemma kwSplitU_keep {T a b : Sig} {U : Finset Sig} {d : Nat} (hd : d < 4)
    (hab : a ≠ b) (haU : a ∈ U) (hbU : b ∉ U) (hzU : bin d a b ∉ U)
    (H : KWRoomsU (insert (bin d a b) U) T) : KWSplitU (insert a (insert b U)) T := by
  classical
  obtain ⟨pol', own', htot', hval', huniq', hrect'⟩ := H
  let z := bin d a b
  let pz := pol' z
  have hS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (Finset.mem_insert_of_mem haU)
  refine ⟨{a}, a, by simp, kwLeafU a, fun v => if v = b then uPolB d pz else pol' v,
    fun v p n => (v ∈ U.erase a ∧ own' v p n) ∨ (own' z p n ∧ v = b ∧ ¬uPickA d pz a p n), ?_, ?_, ?_, ?_⟩
  · intro v p n ho
    rcases ho with ⟨hv, ho⟩ | ⟨ho, hveq, hnb⟩
    · obtain ⟨hva, hvU⟩ := Finset.mem_erase.mp hv
      have hvb : v ≠ b := fun h => hbU (h ▸ hvU)
      obtain ⟨_, hpv, hnv⟩ := hval' v p n ho
      exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvU), by simp [hva]⟩, by simp [hvb, hpv, hnv]⟩
    · subst v
      obtain ⟨_, hpz, hnz⟩ := hval' z p n ho
      have hv := (uPickA_valid hd pz a b p n hpz hnz).2 hnb
      exact ⟨Finset.mem_sdiff.mpr ⟨by simp, by simp [hab.symm]⟩, by simp [hv.1, hv.2]⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨hv, ho1⟩ | ⟨ho1, hv, _⟩ <;> rcases h2 with ⟨hw, ho2⟩ | ⟨ho2, hw, _⟩
    · exact huniq' v w p n ho1 ho2
    · have hvU : v ∈ U := Finset.mem_of_mem_erase hv; rw [huniq' v z p n ho1 ho2] at hvU; exact absurd hvU hzU
    · have hwU : w ∈ U := Finset.mem_of_mem_erase hw; rw [←huniq' z w p n ho1 ho2] at hwU; exact absurd hwU hzU
    · rw [hv, hw]
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨hv, ho1⟩ | ⟨ho1, rfl, hnb1⟩ <;> rcases h2 with ⟨hw, ho2⟩ | ⟨ho2, e2, hnb2⟩
    · exact Or.inl ⟨hv, hrect' v p n p' n' ho1 ho2⟩
    · exact absurd (e2 ▸ Finset.mem_of_mem_erase hv) hbU
    · exact absurd (Finset.mem_of_mem_erase hw) hbU
    · exact Or.inr ⟨hrect' z p n p' n' ho1 ho2, rfl, (uPickA_rect pz a p n p' n').2 hnb1 hnb2⟩
  · intro p n hpT hnT
    obtain ⟨v, hv⟩ := htot' p n hpT hnT
    rcases Finset.mem_insert.mp (hval' v p n hv).1 with rfl | hvU
    · by_cases hpa : uPickA d pz a p n
      · right; obtain ⟨_, hpz, hnz⟩ := hval' z p n hv
        have ha1 := (uPickA_valid hd pz a b p n hpz hnz).1 hpa
        rw [ha1.1, ha1.2]; cases uPolA d pz <;> simp
      · left; exact ⟨b, Or.inr ⟨hv, rfl, hpa⟩⟩
    · by_cases hva : v = a
      · subst hva; right; obtain ⟨_, hpv, hnv⟩ := hval' v p n hv
        rw [hpv, hnv]; cases pol' v <;> simp
      · left; exact ⟨v, Or.inl ⟨Finset.mem_erase.mpr ⟨hva, hvU⟩, hv⟩⟩
theorem kwSplitU_live {T : Sig} {k : Nat} {S : Finset Sig} (run : Live true T k S) (hcard : S.card = k) :
    KWSplitU S T := by
  classical
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, _⟩ := run
    simp at hcard
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
    have hzU : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have hd4 : d < 4 := by rcases hd with h | ⟨_, h⟩ <;> omega
    have hcard' : (insert (bin d a b) U).card = U.card + 1 := Finset.card_insert_of_notMem hzU
    have li := live_size tail
    by_cases haU : a ∈ U
    · by_cases hbU : b ∈ U
      · rw [Finset.insert_eq_of_mem hbU, Finset.insert_eq_of_mem haU] at hcard; omega
      · rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem haU), Finset.card_insert_of_notMem hbU] at hcard
        exact kwSplitU_keep hd4 hab haU hbU hzU (kwTightU tail (by omega))
    · by_cases hbU : b ∈ U
      · rw [Finset.insert_eq_of_mem hbU, Finset.card_insert_of_notMem haU] at hcard
        have hfl := flip_flip hd
        have hfl4 : flipOp d < 4 := by rcases hfl.1 with h | ⟨_, h⟩ <;> omega
        have hbf : bin d a b = bin (flipOp d) b a := bin_flip hd a b
        have hzU' : bin (flipOp d) b a ∉ U := by rw [←hbf]; exact hzU
        have htail' : Live true T k (insert (bin (flipOp d) b a) U) := by rw [←hbf]; exact tail
        have hcard'' : (insert (bin (flipOp d) b a) U).card = k + 1 := by rw [←hbf]; omega
        rw [Finset.insert_comm a b U]
        exact kwSplitU_keep hfl4 hab.symm hbU haU hzU' (kwTightU htail' hcard'')
      · rw [Finset.card_insert_of_notMem (by simp [hab, haU]), Finset.card_insert_of_notMem hbU] at hcard
        obtain ⟨A, g, hAS', hAg, pol0, own0, hval0, huniq0, hrect0, hcov0⟩ := ih tail (by omega)
        set z := bin d a b
        by_cases hzA : z ∈ A
        · let A' := insert a (insert b (A.erase z))
          have hAEU : A.erase z ⊆ U := by
            intro v hv; obtain ⟨hvz, hvA⟩ := Finset.mem_erase.mp hv
            exact (Finset.mem_insert.mp (hAS' hvA)).resolve_left hvz
          have hAeq : insert z (A.erase z) = A := Finset.insert_erase hzA
          have hAg0 : KWRoomsU (insert (bin d a b) (A.erase z)) g := by change KWRoomsU (insert z (A.erase z)) g; rw [hAeq]; exact hAg
          have hAg' : KWRoomsU A' g := kwForkU hd4 hab (fun h => haU (hAEU h)) (fun h => hbU (hAEU h))
            (Finset.notMem_erase z A) hAg0
          have hsdiff : insert a (insert b U) \ A' = insert z U \ A := by
            ext v; simp only [A', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
            constructor
            · rintro ⟨rfl | rfl | hvU, hva, hvb, hvA⟩
              · exact absurd rfl hva
              · exact absurd rfl hvb
              · exact ⟨Or.inr hvU, fun h => hvA ⟨fun e => hzU (e ▸ hvU), h⟩⟩
            · rintro ⟨rfl | hvU, hvA⟩
              · exact absurd hzA hvA
              · exact ⟨Or.inr (Or.inr hvU), fun e => haU (e ▸ hvU), fun e => hbU (e ▸ hvU), fun h => hvA h.2⟩
          refine ⟨A', g, ?_, hAg', pol0, own0, ?_, huniq0, hrect0, hcov0⟩
          · intro v hv; rcases Finset.mem_insert.mp hv with rfl | hv1; simp
            rcases Finset.mem_insert.mp hv1 with rfl | hv2; simp
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hAEU hv2))
          · intro v p n ho; rw [hsdiff]; exact hval0 v p n ho
        · have hAU : A ⊆ U := fun v hv => (Finset.mem_insert.mp (hAS' hv)).resolve_left (fun e => hzA (e ▸ hv))
          have haA : a ∉ A := fun h => haU (hAU h)
          have hbA : b ∉ A := fun h => hbU (hAU h)
          let pz := pol0 z
          let pol : Sig → Bool := fun v => if v = a then uPolA d pz else if v = b then uPolB d pz else pol0 v
          let own : Sig → Row → Row → Prop := fun v p n =>
            (v ∈ U \ A ∧ own0 v p n) ∨
            (own0 z p n ∧ ((v = a ∧ uPickA d pz a p n) ∨ (v = b ∧ ¬uPickA d pz a p n)))
          refine ⟨A, g, fun v hv => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hAU hv)), hAg,
            pol, own, ?_, ?_, ?_, ?_⟩
          · intro v p n ho
            rcases ho with ⟨hvUA, ho⟩ | ⟨ho, ⟨hveq, hpa⟩ | ⟨hveq, hpa⟩⟩
            · obtain ⟨hvU, hvA⟩ := Finset.mem_sdiff.mp hvUA
              have hva : v ≠ a := fun h => haU (h ▸ hvU)
              have hvb : v ≠ b := fun h => hbU (h ▸ hvU)
              obtain ⟨_, hpv, hnv⟩ := hval0 v p n ho
              exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvU), hvA⟩, by simp [pol, hva, hvb, hpv, hnv]⟩
            · subst v
              obtain ⟨_, hpz, hnz⟩ := hval0 z p n ho
              have hv := (uPickA_valid hd4 pz a b p n hpz hnz).1 hpa
              exact ⟨Finset.mem_sdiff.mpr ⟨by simp, haA⟩, by simp [pol, hv.1, hv.2]⟩
            · subst v
              obtain ⟨_, hpz, hnz⟩ := hval0 z p n ho
              have hv := (uPickA_valid hd4 pz a b p n hpz hnz).2 hpa
              exact ⟨Finset.mem_sdiff.mpr ⟨by simp, hbA⟩, by simp [pol, hab.symm, hv.1, hv.2]⟩
          · intro v w p n h1 h2
            rcases h1 with ⟨hv, ho1⟩ | ⟨ho1, ⟨hv, hpa1⟩ | ⟨hv, hpa1⟩⟩ <;>
              rcases h2 with ⟨hw, ho2⟩ | ⟨ho2, ⟨hw, hpa2⟩ | ⟨hw, hpa2⟩⟩
            · exact huniq0 v w p n ho1 ho2
            · have hvU : v ∈ U := (Finset.mem_sdiff.mp hv).1; rw [huniq0 v z p n ho1 ho2] at hvU; exact absurd hvU hzU
            · have hvU : v ∈ U := (Finset.mem_sdiff.mp hv).1; rw [huniq0 v z p n ho1 ho2] at hvU; exact absurd hvU hzU
            · have hwU : w ∈ U := (Finset.mem_sdiff.mp hw).1; rw [←huniq0 z w p n ho1 ho2] at hwU; exact absurd hwU hzU
            · rw [hv, hw]
            · exact absurd hpa1 hpa2
            · have hwU : w ∈ U := (Finset.mem_sdiff.mp hw).1; rw [←huniq0 z w p n ho1 ho2] at hwU; exact absurd hwU hzU
            · exact absurd hpa2 hpa1
            · rw [hv, hw]
          · intro v p n p' n' h1 h2
            rcases h1 with ⟨hv, ho1⟩ | ⟨ho1, ⟨e1, hpa1⟩ | ⟨e1, hpa1⟩⟩ <;>
              rcases h2 with ⟨hw, ho2⟩ | ⟨ho2, ⟨e2, hpa2⟩ | ⟨e2, hpa2⟩⟩
            · exact Or.inl ⟨hv, hrect0 v p n p' n' ho1 ho2⟩
            · exact absurd (e2 ▸ (Finset.mem_sdiff.mp hv).1) haU
            · exact absurd (e2 ▸ (Finset.mem_sdiff.mp hv).1) hbU
            · exact absurd (e1 ▸ (Finset.mem_sdiff.mp hw).1) haU
            · exact Or.inr ⟨hrect0 z p n p' n' ho1 ho2, Or.inl ⟨e1, (uPickA_rect pz a p n p' n').1 hpa1 hpa2⟩⟩
            · exact absurd (e1.symm.trans e2) hab
            · exact absurd (e1 ▸ (Finset.mem_sdiff.mp hw).1) hbU
            · exact absurd (e1.symm.trans e2) hab.symm
            · exact Or.inr ⟨hrect0 z p n p' n' ho1 ho2, Or.inr ⟨e1, (uPickA_rect pz a p n p' n').2 hpa1 hpa2⟩⟩
          · intro p n hpT hnT
            rcases hcov0 p n hpT hnT with ⟨v, hv⟩ | hg
            · obtain ⟨hvSA, _, _⟩ := hval0 v p n hv
              obtain ⟨hvS', hvA⟩ := Finset.mem_sdiff.mp hvSA
              rcases Finset.mem_insert.mp hvS' with rfl | hvU
              · by_cases hpa : uPickA d pz a p n
                · exact Or.inl ⟨a, Or.inr ⟨hv, Or.inl ⟨rfl, hpa⟩⟩⟩
                · exact Or.inl ⟨b, Or.inr ⟨hv, Or.inr ⟨rfl, hpa⟩⟩⟩
              · exact Or.inl ⟨v, Or.inl ⟨Finset.mem_sdiff.mpr ⟨hvU, hvA⟩, hv⟩⟩
            · exact Or.inr hg
def onlyU (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 128 && Nat.blt n 128 && l.all (fun x => (Nat.testBit x p == Nat.testBit x n) || Nat.beq x a)
def findWU (l : List Nat) (p n : Nat) : Nat :=
  (l.find? (fun x => Nat.testBit x p != Nat.testBit x n)).getD 0
def kwPolU (l : List Nat) (q : KwD) : Option Nat :=
  let a := findWU l q.1 q.2.2.1
  bif onlyU l q.1 q.2.2.1 a && onlyU l q.2.2.2.1 q.2.1 a && (Nat.testBit a q.1 != Nat.testBit a q.2.2.2.1) then
    some a
  else none
def kwEdgeU (l : List Nat) (q : KwD) : Option (Nat × Nat) :=
  let a := findWU l q.1 q.2.2.1
  let b := findWU l q.1 q.2.2.2.2.1
  bif onlyU l q.1 q.2.2.1 a && onlyU l q.2.2.2.1 q.2.1 a && (Nat.testBit a q.1 == Nat.testBit a q.2.2.2.1) &&
      onlyU l q.1 q.2.2.2.2.1 b && onlyU l q.2.2.2.2.2 q.2.1 b && (Nat.testBit b q.1 == Nat.testBit b q.2.2.2.2.2) &&
      !(Nat.beq a b) then
    some (a, b)
  else none
def kwListU (l : List Nat) (q : KwD) : Bool :=
  bif Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1 then (kwPolU l q).isSome
  else (kwEdgeU l q).isSome
private lemma onlyU_own {l : List Nat} {T p n a : Nat} {pol : Sig → Bool} {own : Sig → Row → Row → Prop}
    (H : KWOwnU (l.map W).toFinset (W T) pol own)
    (h : onlyU l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 128) (hn : n < 128), own (W a) ⟨p, hp⟩ ⟨n, hn⟩ := by
  simp only [onlyU, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  obtain ⟨v, hv⟩ := H.1 ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm, h1, h2⟩ := H.2.1 v _ _ hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with heq | hxa
  · rw [h1, h2] at heq; cases pol (W x) <;> simp at heq
  · rw [Nat.eq_of_beq_eq_true hxa] at hv; exact hv
private lemma findWU_lt {l : List Nat} (lt : ∀ x ∈ l, x < 2^128) (p n : Nat) : findWU l p n < 2^128 := by
  unfold findWU
  cases hf : l.find? (fun x => Nat.testBit x p != Nat.testBit x n) with
  | none => exact Nat.two_pow_pos 128
  | some x => exact lt x (List.mem_of_find?_eq_some hf)
theorem kwU0_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1)
    (lt : ∀ x ∈ l, x < 2^128) (q : KwD) (hT : kwOK T q = true) (h : kwListU l q = true) :
    Impossible true (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at lb
  obtain ⟨pol, own, H⟩ := kwTightU run (by rw [List.toFinset_card_of_nodup nd, List.length_map]; omega)
  simp only [kwOK, Bool.and_eq_true, Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  dsimp only [kwListU] at h
  cases hsent : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hsent, Bool.cond_false] at h
    dsimp only [kwEdgeU] at h
    cases hchk : (onlyU l q.1 q.2.2.1 (findWU l q.1 q.2.2.1) && onlyU l q.2.2.2.1 q.2.1 (findWU l q.1 q.2.2.1) &&
        (Nat.testBit (findWU l q.1 q.2.2.1) q.1 == Nat.testBit (findWU l q.1 q.2.2.1) q.2.2.2.1) &&
        onlyU l q.1 q.2.2.2.2.1 (findWU l q.1 q.2.2.2.2.1) && onlyU l q.2.2.2.2.2 q.2.1 (findWU l q.1 q.2.2.2.2.1) &&
        (Nat.testBit (findWU l q.1 q.2.2.2.2.1) q.1 == Nat.testBit (findWU l q.1 q.2.2.2.2.1) q.2.2.2.2.2) &&
        !(Nat.beq (findWU l q.1 q.2.2.1) (findWU l q.1 q.2.2.2.2.1)))
    · rw [hchk, Bool.cond_false] at h; cases h
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
      obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, _⟩, h3⟩, h4⟩, _⟩, hne⟩ := hchk
      obtain ⟨_, _, oa1⟩ := onlyU_own H h1 t1 t5
      obtain ⟨_, _, oa2⟩ := onlyU_own H h2 t2 t4
      obtain ⟨_, _, ob1⟩ := onlyU_own H h3 t1 t6
      obtain ⟨_, _, ob2⟩ := onlyU_own H h4 t3 t4
      have ee := H.2.2.1 _ _ _ _ (H.2.2.2 _ _ _ _ _ oa1 oa2) (H.2.2.2 _ _ _ _ _ ob1 ob2)
      have heq := W_inj (findWU_lt lt _ _) (findWU_lt lt _ _) ee
      rw [heq, Nat.beq_refl] at hne; exact Bool.noConfusion hne
  · rw [hsent, Bool.cond_true] at h
    dsimp only [kwPolU] at h
    cases hchk : (onlyU l q.1 q.2.2.1 (findWU l q.1 q.2.2.1) && onlyU l q.2.2.2.1 q.2.1 (findWU l q.1 q.2.2.1) &&
        (Nat.testBit (findWU l q.1 q.2.2.1) q.1 != Nat.testBit (findWU l q.1 q.2.2.1) q.2.2.2.1))
    · rw [hchk, Bool.cond_false] at h; cases h
    · simp only [Bool.and_eq_true, bne_iff_ne] at hchk
      obtain ⟨⟨h1, h2⟩, hdiff⟩ := hchk
      obtain ⟨hp1, _, oa1⟩ := onlyU_own H h1 t1 t5
      obtain ⟨hp2, _, oa2⟩ := onlyU_own H h2 t2 t4
      have v1 := (H.2.1 _ _ _ oa1).2.1
      have v2 := (H.2.1 _ _ _ oa2).2.1
      rw [bit_W] at v1 v2
      exact hdiff (v1.trans v2.symm)
private lemma onlyU_split {l : List Nat} {T p n a : Nat} {A : Finset Sig} {g : Sig}
    {polA : Sig → Bool} {ownA : Sig → Row → Row → Prop}
    {pol0 : Sig → Bool} {own0 : Sig → Row → Row → Prop}
    (hAS : A ⊆ (l.map W).toFinset)
    (hAg : KWOwnU A g polA ownA)
    (hval0 : ∀ v p n, own0 v p n → v ∈ (l.map W).toFinset \ A ∧ bit p v = pol0 v ∧ bit n v = !(pol0 v))
    (hcov0 : ∀ p n, bit p (W T) = true → bit n (W T) = false → (∃ v, own0 v p n) ∨ bit p g ≠ bit n g)
    (h : onlyU l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 128) (hn : n < 128),
      (W a ∈ (l.map W).toFinset \ A ∧ own0 (W a) ⟨p, hp⟩ ⟨n, hn⟩) ∨
      (W a ∈ A ∧ ((bit ⟨p, hp⟩ g = true ∧ bit ⟨n, hn⟩ g = false ∧ ownA (W a) ⟨p, hp⟩ ⟨n, hn⟩) ∨
                  (bit ⟨p, hp⟩ g = false ∧ bit ⟨n, hn⟩ g = true ∧ ownA (W a) ⟨n, hn⟩ ⟨p, hp⟩))) := by
  simp only [onlyU, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  have huniq : ∀ v ∈ (l.map W).toFinset, bit ⟨p, hp⟩ v ≠ bit ⟨n, hn⟩ v → v = W a := by
    intro v hv hne
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W, bit_W] at hne
    rcases hl x hx with heq | hxa
    · exact absurd heq hne
    · rw [Nat.eq_of_beq_eq_true hxa]
  rcases hcov0 ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn) with ⟨v, hv⟩ | hg
  · obtain ⟨hvSA, h1, h2⟩ := hval0 v _ _ hv
    have hne : bit ⟨p, hp⟩ v ≠ bit ⟨n, hn⟩ v := by rw [h1, h2]; cases pol0 v <;> simp
    have hva : v = W a := huniq v (Finset.mem_sdiff.mp hvSA).1 hne
    subst hva; exact Or.inl ⟨hvSA, hv⟩
  · cases hpg : bit ⟨p, hp⟩ g <;> cases hng : bit ⟨n, hn⟩ g
    · exact absurd (hpg.trans hng.symm) hg
    · obtain ⟨v, hv⟩ := hAg.1 ⟨n, hn⟩ ⟨p, hp⟩ hng hpg
      obtain ⟨hvA, h1, h2⟩ := hAg.2.1 v _ _ hv
      have hne : bit ⟨p, hp⟩ v ≠ bit ⟨n, hn⟩ v := by rw [h1, h2]; cases polA v <;> simp
      have hva : v = W a := huniq v (hAS hvA) hne
      subst hva; exact Or.inr ⟨hvA, Or.inr ⟨rfl, rfl, hv⟩⟩
    · obtain ⟨v, hv⟩ := hAg.1 ⟨p, hp⟩ ⟨n, hn⟩ hpg hng
      obtain ⟨hvA, h1, h2⟩ := hAg.2.1 v _ _ hv
      have hne : bit ⟨p, hp⟩ v ≠ bit ⟨n, hn⟩ v := by rw [h1, h2]; cases polA v <;> simp
      have hva : v = W a := huniq v (hAS hvA) hne
      subst hva; exact Or.inr ⟨hvA, Or.inl ⟨rfl, rfl, hv⟩⟩
    · exact absurd (hpg.trans hng.symm) hg
private lemma kwPolU_in_A {l : List Nat} {T a : Nat} {A : Finset Sig} {g : Sig}
    {polA : Sig → Bool} {ownA : Sig → Row → Row → Prop}
    {pol0 : Sig → Bool} {own0 : Sig → Row → Row → Prop}
    (hAS : A ⊆ (l.map W).toFinset)
    (hAg : KWOwnU A g polA ownA)
    (hval0 : ∀ v p n, own0 v p n → v ∈ (l.map W).toFinset \ A ∧ bit p v = pol0 v ∧ bit n v = !(pol0 v))
    (hcov0 : ∀ p n, bit p (W T) = true → bit n (W T) = false → (∃ v, own0 v p n) ∨ bit p g ≠ bit n g)
    {q : KwD} (hT : kwOK T q = true) (hp : kwPolU l q = some a) : W a ∈ A := by
  simp only [kwOK, Bool.and_eq_true, Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1, t2⟩, _⟩, t4⟩, t5⟩, _⟩ := hT
  dsimp only [kwPolU] at hp
  cases hchk : (onlyU l q.1 q.2.2.1 (findWU l q.1 q.2.2.1) && onlyU l q.2.2.2.1 q.2.1 (findWU l q.1 q.2.2.1) &&
      (Nat.testBit (findWU l q.1 q.2.2.1) q.1 != Nat.testBit (findWU l q.1 q.2.2.1) q.2.2.2.1))
  · rw [hchk, Bool.cond_false] at hp; cases hp
  · rw [hchk, Bool.cond_true] at hp
    have ha_eq : a = findWU l q.1 q.2.2.1 := (Option.some.inj hp).symm
    subst ha_eq
    simp only [Bool.and_eq_true, bne_iff_ne] at hchk
    obtain ⟨⟨h1, h2⟩, hdiff⟩ := hchk
    obtain ⟨hp1, _, r1⟩ := onlyU_split hAS hAg hval0 hcov0 h1 t1 t5
    obtain ⟨hp2, _, r2⟩ := onlyU_split hAS hAg hval0 hcov0 h2 t2 t4
    rcases r1 with ⟨hSA1, ho1⟩ | ⟨hA1, _⟩
    · rcases r2 with ⟨_, ho2⟩ | ⟨hA2, _⟩
      · have v1 := (hval0 _ _ _ ho1).2.1
        have v2 := (hval0 _ _ _ ho2).2.1
        rw [bit_W] at v1 v2
        exact False.elim (hdiff (v1.trans v2.symm))
      · exact hA2
    · exact hA1
private lemma kwEdgeU_diff {l : List Nat} {T a b : Nat} {A : Finset Sig} {g : Sig}
    {polA : Sig → Bool} {ownA : Sig → Row → Row → Prop}
    {pol0 : Sig → Bool} {own0 : Sig → Row → Row → Prop}
    (lt : ∀ x ∈ l, x < 2^128)
    (hAS : A ⊆ (l.map W).toFinset)
    (hAg : KWOwnU A g polA ownA)
    (hval0 : ∀ v p n, own0 v p n → v ∈ (l.map W).toFinset \ A ∧ bit p v = pol0 v ∧ bit n v = !(pol0 v))
    (huniq0 : ∀ v w p n, own0 v p n → own0 w p n → v = w)
    (hrect0 : ∀ v p n p' n', own0 v p n → own0 v p' n' → own0 v p n')
    (hcov0 : ∀ p n, bit p (W T) = true → bit n (W T) = false → (∃ v, own0 v p n) ∨ bit p g ≠ bit n g)
    {q : KwD} (hT : kwOK T q = true) (he : kwEdgeU l q = some (a, b)) :
    (W a ∈ A) ↔ (W b ∉ A) := by
  simp only [kwOK, Bool.and_eq_true, Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  dsimp only [kwEdgeU] at he
  cases hchk : (onlyU l q.1 q.2.2.1 (findWU l q.1 q.2.2.1) && onlyU l q.2.2.2.1 q.2.1 (findWU l q.1 q.2.2.1) &&
      (Nat.testBit (findWU l q.1 q.2.2.1) q.1 == Nat.testBit (findWU l q.1 q.2.2.1) q.2.2.2.1) &&
      onlyU l q.1 q.2.2.2.2.1 (findWU l q.1 q.2.2.2.2.1) && onlyU l q.2.2.2.2.2 q.2.1 (findWU l q.1 q.2.2.2.2.1) &&
      (Nat.testBit (findWU l q.1 q.2.2.2.2.1) q.1 == Nat.testBit (findWU l q.1 q.2.2.2.2.1) q.2.2.2.2.2) &&
      !(Nat.beq (findWU l q.1 q.2.2.1) (findWU l q.1 q.2.2.2.2.1)))
  · rw [hchk, Bool.cond_false] at he; cases he
  · rw [hchk, Bool.cond_true] at he
    have ha_eq : a = findWU l q.1 q.2.2.1 := (Prod.mk.inj (Option.some.inj he)).1.symm
    have hb_eq : b = findWU l q.1 q.2.2.2.2.1 := (Prod.mk.inj (Option.some.inj he)).2.symm
    subst ha_eq; subst hb_eq
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hchk
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, hpa_eq⟩, h3⟩, h4⟩, hpb_eq⟩, hne⟩ := hchk
    have hWne : W (findWU l q.1 q.2.2.1) ≠ W (findWU l q.1 q.2.2.2.2.1) := by
      intro ee; have := W_inj (findWU_lt lt _ _) (findWU_lt lt _ _) ee
      rw [this, Nat.beq_refl] at hne; exact Bool.noConfusion hne
    obtain ⟨hp, hna, ra1⟩ := onlyU_split hAS hAg hval0 hcov0 h1 t1 t5
    obtain ⟨hpa, hn, ra2⟩ := onlyU_split hAS hAg hval0 hcov0 h2 t2 t4
    obtain ⟨_, hnb, rb1⟩ := onlyU_split hAS hAg hval0 hcov0 h3 t1 t6
    obtain ⟨hpb, _, rb2⟩ := onlyU_split hAS hAg hval0 hcov0 h4 t3 t4
    have hA_claim : ∀ (x : Nat) (hxA : W x ∈ A) (hxe : Nat.testBit x q.1 = Nat.testBit x q.2.2.2.1)
        (r1 : (bit ⟨q.1, hp⟩ g = true ∧ bit ⟨q.2.2.1, hna⟩ g = false ∧ ownA (W x) ⟨q.1, hp⟩ ⟨q.2.2.1, hna⟩) ∨
              (bit ⟨q.1, hp⟩ g = false ∧ bit ⟨q.2.2.1, hna⟩ g = true ∧ ownA (W x) ⟨q.2.2.1, hna⟩ ⟨q.1, hp⟩))
        (r2 : (bit ⟨q.2.2.2.1, hpa⟩ g = true ∧ bit ⟨q.2.1, hn⟩ g = false ∧ ownA (W x) ⟨q.2.2.2.1, hpa⟩ ⟨q.2.1, hn⟩) ∨
              (bit ⟨q.2.2.2.1, hpa⟩ g = false ∧ bit ⟨q.2.1, hn⟩ g = true ∧ ownA (W x) ⟨q.2.1, hn⟩ ⟨q.2.2.2.1, hpa⟩)),
        (bit ⟨q.1, hp⟩ g = true ∧ ownA (W x) ⟨q.1, hp⟩ ⟨q.2.1, hn⟩) ∨
        (bit ⟨q.1, hp⟩ g = false ∧ ownA (W x) ⟨q.2.1, hn⟩ ⟨q.1, hp⟩) := by
      intro x _ hxe r1 r2
      rcases r1 with ⟨hpg, _, o1⟩ | ⟨hpg, _, o1⟩ <;> rcases r2 with ⟨_, _, o2⟩ | ⟨_, _, o2⟩
      · exact Or.inl ⟨hpg, hAg.2.2.2 _ _ _ _ _ o1 o2⟩
      · have v1 := (hAg.2.1 _ _ _ o1).2.1; have v2 := (hAg.2.1 _ _ _ o2).2.2
        rw [bit_W] at v1 v2; rw [hxe, v2] at v1; cases polA (W x) <;> simp at v1
      · have v1 := (hAg.2.1 _ _ _ o1).2.2; have v2 := (hAg.2.1 _ _ _ o2).2.1
        rw [bit_W] at v1 v2; rw [hxe, v2] at v1; cases polA (W x) <;> simp at v1
      · exact Or.inr ⟨hpg, hAg.2.2.2 _ _ _ _ _ o2 o1⟩
    constructor
    · intro haA hbA
      rcases ra1 with ⟨hSA, _⟩ | ⟨_, ra1'⟩
      · exact (Finset.mem_sdiff.mp hSA).2 haA
      rcases ra2 with ⟨hSA, _⟩ | ⟨_, ra2'⟩
      · exact (Finset.mem_sdiff.mp hSA).2 haA
      rcases rb1 with ⟨hSA, _⟩ | ⟨_, rb1'⟩
      · exact (Finset.mem_sdiff.mp hSA).2 hbA
      rcases rb2 with ⟨hSA, _⟩ | ⟨_, rb2'⟩
      · exact (Finset.mem_sdiff.mp hSA).2 hbA
      have ha_o := hA_claim _ haA hpa_eq ra1' ra2'
      have hb_o : (bit ⟨q.1, hp⟩ g = true ∧ ownA (W (findWU l q.1 q.2.2.2.2.1)) ⟨q.1, hp⟩ ⟨q.2.1, hn⟩) ∨
                  (bit ⟨q.1, hp⟩ g = false ∧ ownA (W (findWU l q.1 q.2.2.2.2.1)) ⟨q.2.1, hn⟩ ⟨q.1, hp⟩) := by
        rcases rb1' with ⟨hpg, _, o1⟩ | ⟨hpg, _, o1⟩ <;> rcases rb2' with ⟨_, _, o2⟩ | ⟨_, _, o2⟩
        · exact Or.inl ⟨hpg, hAg.2.2.2 _ _ _ _ _ o1 o2⟩
        · have v1 := (hAg.2.1 _ _ _ o1).2.1; have v2 := (hAg.2.1 _ _ _ o2).2.2
          rw [bit_W] at v1 v2; rw [hpb_eq, v2] at v1; cases polA (W (findWU l q.1 q.2.2.2.2.1)) <;> simp at v1
        · have v1 := (hAg.2.1 _ _ _ o1).2.2; have v2 := (hAg.2.1 _ _ _ o2).2.1
          rw [bit_W] at v1 v2; rw [hpb_eq, v2] at v1; cases polA (W (findWU l q.1 q.2.2.2.2.1)) <;> simp at v1
        · exact Or.inr ⟨hpg, hAg.2.2.2 _ _ _ _ _ o2 o1⟩
      rcases ha_o with ⟨hg1, oa⟩ | ⟨hg1, oa⟩ <;> rcases hb_o with ⟨hg2, ob⟩ | ⟨hg2, ob⟩
      · exact hWne (hAg.2.2.1 _ _ _ _ oa ob)
      · rw [hg1] at hg2; cases hg2
      · rw [hg1] at hg2; cases hg2
      · exact hWne (hAg.2.2.1 _ _ _ _ oa ob)
    · intro hbNA
      by_contra haNA
      rcases ra1 with ⟨_, oa1⟩ | ⟨hA, _⟩
      · rcases ra2 with ⟨_, oa2⟩ | ⟨hA, _⟩
        · rcases rb1 with ⟨_, ob1⟩ | ⟨hA, _⟩
          · rcases rb2 with ⟨_, ob2⟩ | ⟨hA, _⟩
            · exact hWne (huniq0 _ _ _ _ (hrect0 _ _ _ _ _ oa1 oa2) (hrect0 _ _ _ _ _ ob1 ob2))
            · exact hbNA hA
          · exact hbNA hA
        · exact haNA hA
      · exact haNA hA
def kwU1 (kwAt : Nat → KwD) (l : List Nat) (e0 e1 e2 : Nat) : Bool :=
  let q0 := kwAt e0
  bif Nat.beq q0.1 q0.2.2.2.2.2 && Nat.beq q0.2.1 q0.2.2.2.2.1 then
    match kwPolU l q0, kwPolU l (kwAt e1), kwEdgeU l (kwAt e2) with
    | some a, some b, some (a', b') => Nat.beq a a' && Nat.beq b b'
    | _, _, _ => false
  else
    match kwEdgeU l q0, kwEdgeU l (kwAt e1), kwEdgeU l (kwAt e2) with
    | some (a, b), some (b', c), some (c', a') => Nat.beq b b' && Nat.beq c c' && Nat.beq a a'
    | _, _, _ => false
theorem kwU1_sound {T k : Nat} {kwAt : Nat → KwD} {l : List Nat}
    (nd : (l.map W).Nodup) (size : l.length = k) (lt : ∀ x ∈ l, x < 2^128)
    {e0 e1 e2 : Nat} (h0 : kwOK T (kwAt e0) = true) (h1 : kwOK T (kwAt e1) = true) (h2 : kwOK T (kwAt e2) = true)
    (h : kwU1 kwAt l e0 e1 e2 = true) : Impossible true (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  have hcard : (l.map W).toFinset.card = k := by rw [List.toFinset_card_of_nodup nd, List.length_map, size]
  have hk_cases : k' + 1 = k ∨ k' = k := by omega
  rcases hk_cases with htight | heq
  ·
    obtain ⟨pol, own, H⟩ := kwTightU run (by omega)
    have hKWS : KWSplitU (l.map W).toFinset (W T) := by
      refine ⟨∅, zero, Finset.empty_subset _, ⟨fun _ => true, fun _ _ _ => False, ?_, ?_, ?_, ?_⟩,
        pol, own, ?_, H.2.2.1, H.2.2.2, ?_⟩
      · intro p n hp _; rw [bit_zero] at hp; cases hp
      · intro _ _ _ h; exact False.elim h
      · intro _ _ _ _ h; exact False.elim h
      · intro _ _ _ _ _ h; exact False.elim h
      · intro v p n ho; obtain ⟨hv, h1, h2⟩ := H.2.1 v p n ho; exact ⟨by simp [hv], h1, h2⟩
      · intro p n hp hn; exact Or.inl (H.1 p n hp hn)
    obtain ⟨A, g, hAS, ⟨polA, ownA, hAg⟩, pol0, own0, hval0, huniq0, hrect0, hcov0⟩ := hKWS
    dsimp only [kwU1] at h
    cases hsent : (Nat.beq (kwAt e0).1 (kwAt e0).2.2.2.2.2 && Nat.beq (kwAt e0).2.1 (kwAt e0).2.2.2.2.1)
    · rw [hsent, Bool.cond_false] at h
      cases r0 : kwEdgeU l (kwAt e0) with
      | none => rw [r0] at h; cases h
      | some p0 =>
      cases r1 : kwEdgeU l (kwAt e1) with
      | none => rw [r0, r1] at h; cases h
      | some p1 =>
      cases r2 : kwEdgeU l (kwAt e2) with
      | none => rw [r0, r1, r2] at h; cases h
      | some p2 =>
        rw [r0, r1, r2] at h; simp only [Bool.and_eq_true] at h
        have d0 := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h0 r0
        have d1 := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h1 r1
        have d2 := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h2 r2
        rw [←Nat.eq_of_beq_eq_true h.1.1] at d1
        rw [←Nat.eq_of_beq_eq_true h.1.2, ←Nat.eq_of_beq_eq_true h.2] at d2
        tauto
    · rw [hsent, Bool.cond_true] at h
      cases r0 : kwPolU l (kwAt e0) with
      | none => rw [r0] at h; cases h
      | some a =>
      cases r1 : kwPolU l (kwAt e1) with
      | none => rw [r0, r1] at h; cases h
      | some b =>
      cases r2 : kwEdgeU l (kwAt e2) with
      | none => rw [r0, r1, r2] at h; cases h
      | some p2 =>
        rw [r0, r1, r2] at h; simp only [Bool.and_eq_true] at h
        have ha := kwPolU_in_A hAS hAg hval0 hcov0 h0 r0
        have hb := kwPolU_in_A hAS hAg hval0 hcov0 h1 r1
        have de := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h2 r2
        rw [←Nat.eq_of_beq_eq_true h.1, ←Nat.eq_of_beq_eq_true h.2] at de
        tauto
  · obtain ⟨A, g, hAS, ⟨polA, ownA, hAg⟩, pol0, own0, hval0, huniq0, hrect0, hcov0⟩ := kwSplitU_live run (by omega)
    dsimp only [kwU1] at h
    cases hsent : (Nat.beq (kwAt e0).1 (kwAt e0).2.2.2.2.2 && Nat.beq (kwAt e0).2.1 (kwAt e0).2.2.2.2.1)
    · rw [hsent, Bool.cond_false] at h
      cases r0 : kwEdgeU l (kwAt e0) with
      | none => rw [r0] at h; cases h
      | some p0 =>
      cases r1 : kwEdgeU l (kwAt e1) with
      | none => rw [r0, r1] at h; cases h
      | some p1 =>
      cases r2 : kwEdgeU l (kwAt e2) with
      | none => rw [r0, r1, r2] at h; cases h
      | some p2 =>
        rw [r0, r1, r2] at h; simp only [Bool.and_eq_true] at h
        have d0 := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h0 r0
        have d1 := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h1 r1
        have d2 := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h2 r2
        rw [←Nat.eq_of_beq_eq_true h.1.1] at d1
        rw [←Nat.eq_of_beq_eq_true h.1.2, ←Nat.eq_of_beq_eq_true h.2] at d2
        tauto
    · rw [hsent, Bool.cond_true] at h
      cases r0 : kwPolU l (kwAt e0) with
      | none => rw [r0] at h; cases h
      | some a =>
      cases r1 : kwPolU l (kwAt e1) with
      | none => rw [r0, r1] at h; cases h
      | some b =>
      cases r2 : kwEdgeU l (kwAt e2) with
      | none => rw [r0, r1, r2] at h; cases h
      | some p2 =>
        rw [r0, r1, r2] at h; simp only [Bool.and_eq_true] at h
        have ha := kwPolU_in_A hAS hAg hval0 hcov0 h0 r0
        have hb := kwPolU_in_A hAS hAg hval0 hcov0 h1 r1
        have de := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h2 r2
        rw [←Nat.eq_of_beq_eq_true h.1, ←Nat.eq_of_beq_eq_true h.2] at de
        tauto
def hiM : Nat → Nat
  | 0 => dup64 0x2222222222222222
  | 1 => dup64 0x0c0c0c0c0c0c0c0c
  | 2 => dup64 0x00f000f000f000f0
  | 3 => dup64 0x0000ff000000ff00
  | 4 => dup64 0x00000000ffff0000
  | _ => mk128 0 0xffffffff00000000
def loM : Nat → Nat
  | 0 => dup64 0x4444444444444444
  | 1 => dup64 0x3030303030303030
  | 2 => dup64 0x0f000f000f000f00
  | 3 => dup64 0x00ff000000ff0000
  | 4 => dup64 0x0000ffff00000000
  | _ => mk128 0x00000000ffffffff 0
def keM : Nat → Nat
  | 0 => dup64 0x9999999999999999
  | 1 => dup64 0xc3c3c3c3c3c3c3c3
  | 2 => dup64 0xf00ff00ff00ff00f
  | 3 => dup64 0xff0000ffff0000ff
  | 4 => dup64 0xffff00000000ffff
  | _ => mk128 0xffffffff00000000 0x00000000ffffffff
def shM : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | 4 => 16
  | _ => 32
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.shiftLeft (Nat.land v (hiM i)) (shM i))) (Nat.shiftRight (Nat.land v (loM i)) (shM i))
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 128 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 128 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 6) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts
  decide +kernel
theorem swap_ok (i : Nat) (hi : i < 6) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext
  intro r
  rw [bit_W,bit_rename,bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : (Nat.shiftLeft (Nat.land v (hiM i)) (shM i)).testBit r.val = (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      exact Nat.testBit_shiftLeft ..
    have s2 : (Nat.shiftRight (Nat.land v (loM i)) (shM i)).testBit r.val = (Nat.land v (loM i)).testBit (shM i + r.val) := by
      exact Nat.testBit_shiftRight ..
    unfold swapN
    rw [tb_lor,tb_lor,s1,s2,tb_land,tb_land,tb_land]
  rw [e]
  rcases (swap_facts ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (sig i r).val = r.val at h2
    rw [h2]
    simp only [] at h1 h3 h4
    rw [h1,h4]
    cases hd : decide (shM i ≤ r.val)
    · simp
    · rw [hd,Bool.true_and] at h3
      rw [h3]; simp
  · change (sig i r).val = r.val - shM i at h3
    rw [h3]
    simp only [] at h1 h2 h4 h5
    rw [h1,h4,h5,decide_eq_true h2]
    simp
  · change (sig i r).val = shM i + r.val at h2
    rw [h2]
    simp only [] at h1 h3 h4
    rw [h1,h4]
    cases hd : decide (shM i ≤ r.val)
    · simp
    · rw [hd,Bool.true_and] at h3
      rw [h3]; simp
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
def sigN : List Nat → Row → Row
  | [], r => r
  | i::l, r => sig i (sigN l r)
theorem rename_comp (f g : Row → Row) (a : Sig) : rename f (rename g a) = rename (fun r => g (f r)) a := by
  apply bit_ext; intro r; rw [bit_rename, bit_rename, bit_rename]
theorem permN_ok (l : List Nat) (hl : l.all (fun i => Nat.blt i 6) = true) :
    (∀ v, W (permN l v) = rename (sigN l) (W v)) ∧ Function.Surjective (sigN l) := by
  induction l with
  | nil =>
    refine ⟨fun v => ?_, fun r => ⟨r, rfl⟩⟩
    apply bit_ext; intro r; rw [bit_rename]; rfl
  | cons i l ih =>
    simp only [List.all_cons, Bool.and_eq_true, Nat.blt_eq] at hl
    obtain ⟨ihW, ihS⟩ := ih hl.2
    have hsi : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hl.1⟩ r).2⟩
    refine ⟨fun v => ?_, fun r => by obtain ⟨r1, hr1⟩ := hsi r; obtain ⟨r2, hr2⟩ := ihS r1; exact ⟨r2, by simp [sigN, hr2, hr1]⟩⟩
    change W (permN l (swapN i v)) = rename (sigN (i::l)) (W v)
    rw [ihW (swapN i v), swap_ok i hl.1 v, rename_comp]
    rfl
def symOK (T : Nat) (l : List Nat) : Bool := (l.all fun i => Nat.blt i 6) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true] at hT
  obtain ⟨hW, onto⟩ := permN_ok l hT.1
  intro k' hk run
  have r2 := live_rename run (sigN l) onto
  rw [←hW T, Nat.eq_of_beq_eq_true hT.2] at r2
  apply h k' hk
  have : ((s.map (permN l)).map W).toFinset = (s.map W).toFinset.image (rename (sigN l)) := by
    ext v
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, hW]
  rw [this]
  exact r2
abbrev StD := List Nat × List (List Nat)
def picks : List Nat → List (Nat × List Nat)
  | [] => []
  | x::xs => (x,xs) :: (picks xs).map fun p => (p.1,x::p.2)
def pairs : List Nat → List (Nat × Nat × List Nat)
  | [] => []
  | x::xs => ((picks xs).map fun p => (x,p.1,p.2)) ++ (pairs xs).map fun p => (p.1,p.2.1,x::p.2.2)
theorem picks_ok {l : List Nat} {a : Nat} (h : a ∈ l) : ∃ p ∈ picks l, p.1 = a ∧ (a::p.2).Perm l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨(a,xs),by simp [picks],rfl,List.Perm.refl _⟩
    · obtain ⟨p,hp,rfl,q⟩ := ih h
      refine ⟨(p.1,x::p.2),?_,rfl,?_⟩
      · simp only [picks,List.mem_cons,List.mem_map]
        exact Or.inr ⟨p,hp,rfl⟩
      · exact (List.Perm.swap x p.1 p.2).trans (q.cons x)
theorem pairs_ok {l : List Nat} {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    ∃ p ∈ pairs l, (p.1::p.2.1::p.2.2).Perm l ∧ ((p.1 = a ∧ p.2.1 = b) ∨ (p.1 = b ∧ p.2.1 = a)) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    have first (c : Nat) (hc : c ∈ xs) : ∃ p ∈ pairs (x::xs), (p.1::p.2.1::p.2.2).Perm (x::xs) ∧ p.1 = x ∧ p.2.1 = c := by
      obtain ⟨p,hp,rfl,q⟩ := picks_ok hc
      refine ⟨(x,p.1,p.2),?_,q.cons x,rfl,rfl⟩
      simp only [pairs,List.mem_append,List.mem_map]
      exact Or.inl ⟨p,hp,rfl⟩
    rcases List.mem_cons.mp ha with rfl | ha2
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd rfl hab
      · obtain ⟨p,h1,h2,h3,h4⟩ := first b hb
        exact ⟨p,h1,h2,Or.inl ⟨h3,h4⟩⟩
    · rcases List.mem_cons.mp hb with e | hb
      · subst e
        obtain ⟨p,h1,h2,h3,h4⟩ := first a ha2
        exact ⟨p,h1,h2,Or.inr ⟨h3,h4⟩⟩
      · obtain ⟨p,hp,q,e⟩ := ih ha2 hb
        refine ⟨(p.1,p.2.1,x::p.2.2),?_,?_,e⟩
        · simp only [pairs,List.mem_append,List.mem_map]
          exact Or.inr ⟨p,hp,rfl⟩
        · exact ((List.Perm.swap x p.2.1 p.2.2).cons p.1).trans ((List.Perm.swap x p.1 _).trans (q.cons x))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def beqL : List Nat → List Nat → Bool
  | [],[] => true
  | x::xs,y::ys => Nat.beq x y && beqL xs ys
  | _,_ => false
theorem beqL_ok {a b : List Nat} (h : beqL a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => simp [beqL] at h
  | cons x xs ih => cases b with
    | nil => simp [beqL] at h
    | cons y ys =>
      simp only [beqL,Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1,ih h.2]
def ins (z : Nat) : List Nat → List Nat
  | [] => [z]
  | x::xs => bif Nat.ble z x then z::x::xs else x :: ins z xs
theorem mem_ins {z v : Nat} {l : List Nat} : v ∈ ins z l ↔ v = z ∨ v ∈ l := by
  induction l with
  | nil => simp [ins]
  | cons x xs ih =>
    unfold ins
    cases Nat.ble z x
    · simp only [cond_false,List.mem_cons,ih]
      tauto
    · simp
def kidN (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  ins z (bif ka then ins a (bif kb then ins b rest else rest) else bif kb then ins b rest else rest)
theorem kid_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidN rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v
  cases ka <;> cases kb <;> simp [kidN,kidW,kept,mem_ins] <;> aesop
def keeps : List (Bool × Bool) := [(true,true),(true,false),(false,true),(false,false)]
def bl (b : Bool) : Nat := bif b then 1 else 0
def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | m + 1, i => f i && span f m (i + 1)
theorem span_ok {f : Nat → Bool} : ∀ {m lo : Nat}, span f m lo = true → ∀ i, lo ≤ i → i < lo + m → f i = true
  | 0, _, _, _, h1, h2 => by omega
  | m + 1, lo, h, i, h1, h2 => by
    simp only [span, Bool.and_eq_true] at h
    by_cases he : i = lo
    · subst he; exact h.1
    · exact span_ok h.2 i (by omega) (by omega)
abbrev sp (f : Nat → Bool) (m lo : Nat) : Prop := ∀ j, lo ≤ j → j < lo + m → f j = true
theorem range_split {P : Nat → Prop} {a b c : Nat}
    (h1 : ∀ i, a ≤ i → i < b → P i) (h2 : ∀ i, b ≤ i → i < c → P i) :
    ∀ i, a ≤ i → i < c → P i := fun i ha hc =>
  if h : i < b then h1 i ha h else h2 i (by omega) hc
def mkCutF (u : Bool) (zAt : Nat → SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := zAt c.1
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2) c.2)
structure FTabs where
  nCuts : Nat
  cutAt : Nat → CutV
  posRows : List (Nat × Nat)
  nKws : Nat
  kwAt : Nat → KwD
  nKcs : Nat
  kcAt : Nat → List Nat
  nPerms : Nat
  permAt : Nat → List Nat
def sortN (l : List Nat) : List Nat := l.foldr ins []
theorem mem_sortN {v : Nat} {l : List Nat} : v ∈ sortN l ↔ v ∈ l := by
  induction l with
  | nil => simp [sortN]
  | cons x xs ih =>
    change v ∈ ins x (sortN xs) ↔ _
    rw [mem_ins,ih]
    simp
inductive BTree (α : Type) where
  | l (vs : List α)
  | n (a b : BTree α)
abbrev TL {α : Type} (vs : List α) : BTree α := BTree.l vs
abbrev TN {α : Type} (a b : BTree α) : BTree α := BTree.n a b
def BTree.go {α : Type} : BTree α → Nat → List α
  | .l vs, _ => vs
  | .n a b, k => bif Nat.beq (k % 2) 0 then a.go (k / 2) else b.go (k / 2)
def BTree.get {α : Type} (d : α) (t : BTree α) (i : Nat) : α :=
  (t.go (i / 8)).getD (i % 8) d
def kcCheck (u : Bool) (k : Nat) (kwAt : Nat → KwD) (kd : List Nat) : List Nat → Bool
  | [e0, e1, e2] => Nat.beq kd.length k && (bif u then kwU1 kwAt kd e0 e1 e2 else kwK3 kwAt kd e0 e1 e2)
  | [e0, e1, e2, e3, e4, e5] => !u && Nat.beq (Nat.add kd.length 1) k && kwK4 kwAt kd e0 e1 e2 e3 e4 e5
  | _ => false
def hintOK (u : Bool) (k : Nat) (nextN : Nat) (nextAt : Nat → List Nat) (t : FTabs)
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i 2000 then
    Nat.blt i t.nCuts && cutEval u k rest a b z ka kb (t.cutAt i)
  else bif Nat.blt i 10000 then
    let j := i - 2000
    let kd := kidN rest a b z ka kb
    Nat.blt j t.nKws && Nat.beq kd.length (k+1) && (bif u then kwListU kd (t.kwAt j) else kwList kd (t.kwAt j))
  else bif Nat.blt i 30000 then
    let j := i - 10000
    let kd := kidN rest a b z ka kb
    Nat.blt j t.nKcs && kcCheck u k t.kwAt kd (t.kcAt j)
  else
    let code := i - 30000
    let pi := code % t.nPerms
    let nj := code / t.nPerms
    Nat.blt pi t.nPerms && Nat.blt nj nextN &&
      let pl := t.permAt pi
      let kd := kidN rest a b z ka kb
      beqL (bif pl.isEmpty then kd else sortN (kd.map (permN pl))) (nextAt nj)
def unpackW (swAt : Nat → Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | n + 1, x, acc =>
    let v := x % 4096
    bif Nat.beq v 0 then acc else swAt (v - 1) :: unpackW swAt n (x / 4096) acc
def getW (swAt : Nat → Nat) (p : Nat × Nat) : List Nat :=
  unpackW swAt 5 p.1 (unpackW swAt 5 p.2 [])
def unpackSh1 : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, x =>
    let v := x % 4096
    bif Nat.beq v 0 then [] else (v - 1) :: unpackSh1 n (x / 4096)
def takeSh : List Nat → List Nat × List Nat
  | [] => ([], [])
  | w :: ws =>
    let h := unpackSh1 5 w
    bif w.testBit 60 then
      let r := takeSh ws
      (h ++ r.1, r.2)
    else (h, ws)
def unpackSp : List Nat → List (Nat × Nat × Nat)
  | [] => []
  | w :: ws =>
    let v0 := w % 1073741824
    let v1 := (w / 1073741824) % 1073741824
    let h0 := v0 / 2048
    let h1 := v1 / 2048
    let rest := unpackSp ws
    let r1 := bif Nat.beq h1 0 then rest else (v1 % 64, (v1 / 64) % 32, h1 - 1) :: rest
    bif Nat.beq h0 0 then r1 else (v0 % 64, (v0 / 64) % 32, h0 - 1) :: r1
def splitIdx (idx : Nat) : List (Nat × Nat × Nat) → List (Nat × Nat) × List (Nat × Nat × Nat)
  | [] => ([], [])
  | (p, cid, h) :: xs =>
    bif Nat.beq p idx then
      let r := splitIdx idx xs
      ((cid, h) :: r.1, r.2)
    else ([], (p, cid, h) :: xs)
def allPairsIdx (f : Nat × Nat × List Nat → List (Nat × Nat) → Bool) :
    Nat → List (Nat × Nat × List Nat) → List (Nat × Nat × Nat) → Bool
  | _, [], _ => true
  | idx, p :: ps, sp =>
    let r := splitIdx idx sp
    f p r.1 && allPairsIdx f (idx + 1) ps r.2
theorem allPairsIdx_ok {f idx ps sp} (h : allPairsIdx f idx ps sp = true) :
    ∀ p ∈ ps, ∃ hs, f p hs = true := by
  induction ps generalizing idx sp with
  | nil => intro p hp; cases hp
  | cons q ps ih =>
    intro p hp
    simp only [allPairsIdx, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨_, h.1⟩
    · exact ih h.2 p hp
def keepsIdx : List (Bool × Bool × Nat) := [(true,true,0),(true,false,1),(false,true,2),(false,false,3)]
def kidOK (u : Bool) (k rlen : Nat) (nextN : Nat) (nextAt : Nat → List Nat) (t : FTabs)
    (pCuts : List PCutV) (pRest : List (Nat × Nat × Nat)) (rest : List Nat) (hints : List (Nat × Nat))
    (a b z oBase : Nat) (kk : Bool × Bool × Nat) : Bool :=
  Nat.blt k (Nat.add rlen (Nat.add (bl kk.1) (bl kk.2.1))) ||
  hints.any (fun ch => (Nat.beq ch.1 0 || Nat.beq ch.1 (Nat.add oBase kk.2.2)) &&
    hintOK u k nextN nextAt t rest a b z kk.1 kk.2.1 ch.2) ||
  pCuts.any (pCutEval u k z kk.1 kk.2.1) ||
  pRest.any (fun r => sepFast u r.2.1 r.2.2 a b z kk.1 kk.2.1)
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (T : Nat) (k : Nat) (nextN : Nat) (nextAt : Nat → List Nat) (t : FTabs)
    (shCuts : List CutV) (s : List Nat) (p : Nat × Nat × List Nat) (hints : List (Nat × Nat)) : Bool :=
  let rlen := p.2.2.length
  let pRest := sepPair u T t.posRows p.2.2
  let pCuts := prepCuts u shCuts p.2.2 p.1 p.2.1
  (opsOf u).all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      let oBase := Nat.add (Nat.mul o 4) 1
      keepsIdx.all (kidOK u k rlen nextN nextAt t pCuts pRest p.2.2 hints p.1 p.2.1 z oBase)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2^128)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^128 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil =>
      simp only [asc,Nat.blt_eq] at h
      simpa using h
    | cons y l =>
      simp only [asc,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨?_,i1⟩,?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (by simp))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1,h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd,?_⟩
  refine nd.map_on ?_
  intro x hx y hy e
  exact W_inj (h2 x hx) (h2 y hy) e
def stOKF (u : Bool) (T : Nat) (t : FTabs) (k : Nat) (nextN : Nat) (nextAt : Nat → List Nat)
    (s : List Nat) (hs : List Nat) : Bool :=
  let sh := takeSh hs
  let shCuts := (sh.1.filter (fun i => Nat.blt i t.nCuts)).map t.cutAt
  asc s && !(mem1 T s) && allPairsIdx (pairOK u T k nextN nextAt t shCuts s) 0 (pairs s) (unpackSp sh.2)
abbrev FTabsP (u : Bool) (R : List Nat) (T : Nat) (t : FTabs) : Prop :=
  (∀ i < t.nCuts, CutP u R T (t.cutAt i)) ∧
  t.posRows.all (posOK T) = true ∧
  (∀ i < t.nKws, kwOK T (t.kwAt i) = true) ∧
  (∀ i < t.nKcs, (t.kcAt i).all (fun e => Nat.blt e t.nKws) = true) ∧
  (∀ i < t.nPerms, symOK T (t.permAt i) = true)
theorem FTabsP.c {u R T t} (h : FTabsP u R T t) : ∀ i < t.nCuts, CutP u R T (t.cutAt i) := h.1
theorem FTabsP.s {u R T t} (h : FTabsP u R T t) : t.posRows.all (posOK T) = true := h.2.1
theorem FTabsP.k {u R T t} (h : FTabsP u R T t) : ∀ i < t.nKws, kwOK T (t.kwAt i) = true := h.2.2.1
theorem FTabsP.kc {u R T t} (h : FTabsP u R T t) : ∀ i < t.nKcs, (t.kcAt i).all (fun e => Nat.blt e t.nKws) = true := h.2.2.2.1
theorem FTabsP.p {u R T t} (h : FTabsP u R T t) : ∀ i < t.nPerms, symOK T (t.permAt i) = true := h.2.2.2.2
def LevelNF (u : Bool) (T k n : Nat) (stAt : Nat → List Nat) : Prop :=
  ∀ j < n, Impossible u (W T) k ((stAt j).map W).toFinset
theorem cutsGoodF {u R T nZ nC} {zAt : Nat → SliceD} {cAt : Nat → Nat × List (Nat × Nat × Nat)}
    (hZ : ∀ i < nZ, SliceN u R T (zAt i))
    (hC : span (fun i => Nat.blt (cAt i).1 nZ) nC 0 = true) :
    ∀ i < nC, CutP u R T (mkCutF u zAt (cAt i)) := by
  intro i hi
  have hlt : (cAt i).1 < nZ := by simpa only [Nat.blt_eq] using span_ok hC i (Nat.zero_le i) (by omega)
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩ := hZ (cAt i).1 hlt
  have ps : PS u f (roots.map observe) (initPool (zAt (cAt i).1).1 (zAt (cAt i).1).2.2) := by
    intro v hv'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩ := mkPool_ok (cAt i).2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  refine ⟨f,roots,bank,dom,nc,?_,b2,lo⟩
  simpa [mkCutF] using b1
theorem stStepF {u R T E t k nextN nextAt s hs} (hB : baseOK T R E = true) (ht : FTabsP u R T t)
    (hn : LevelNF u T k nextN nextAt)
    (h : stOKF u T t k nextN nextAt s hs = true) : Impossible u (W T) (k+1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  simp only [stOKF,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨ha,hT⟩,hz⟩ := h
  obtain ⟨nd,ndW⟩ := asc_nodup ha
  have lt := (asc_ok ha).2
  have hTm : W T ∉ s.map W := by
    intro hm
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hm
    have := W_inj (lt x hx) b.lt e
    subst this
    have : mem1 x s = true := List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
    rw [hT] at this
    exact Bool.noConfusion this
  apply enum_step ndW hTm
  intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
  obtain ⟨a,ham,rfl⟩ := List.mem_map.mp ha'
  obtain ⟨c,hcm,rfl⟩ := List.mem_map.mp hb'
  have hac : a ≠ c := fun h => hab (by rw [h])
  have inOps : ∀ {o : Nat}, allowed u o → o ∈ opsOf u := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · have : o = 0 ∨ o = 1 := by omega
        simpa [opsOf] using this
      · exact Bool.noConfusion h
    · have : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases h with h | ⟨_,h⟩ <;> omega
      simpa [opsOf] using this
  have opk : ∀ {o : Nat}, allowed u o → opOK u o = true := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · simpa only [opOK,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  obtain ⟨p,hp,perm,ho⟩ := pairs_ok ham hcm hac
  obtain ⟨x,hx⟩ := allPairsIdx_ok hz p hp
  have core : ∀ (o : Nat) (ja jb : Bool), allowed u o → W (nb o p.1 p.2.1) = bin d (W a) (W c) →
      (p.2.2.length + (bl ja + bl jb) ≤ k) →
      Impossible u (W T) k (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).toFinset := by
    intro o ja jb ho4 hW hl
    have hf := List.all_eq_true.mp hx o (inOps ho4)
    simp only [Bool.or_eq_true] at hf
    have pm (v : Nat) : v ∈ s ↔ v = p.1 ∨ v = p.2.1 ∨ v ∈ p.2.2 := by
      rw [←perm.mem_iff]
      simp
    rcases hf with ((hf | hf) | hf) | hf
    · exfalso
      obtain ⟨y,hy,e⟩ := List.any_eq_true.mp hf
      apply fresh
      rw [←hW,←Nat.eq_of_beq_eq_true e]
      exact List.mem_map_of_mem hy
    · exfalso
      apply hprop.1
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      rfl
    · exfalso
      apply hprop.2
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      exact W_full
    have hki : ∃ ki, (ja, jb, ki) ∈ keepsIdx := by
      cases ja <;> cases jb
      · exact ⟨3, by simp [keepsIdx]⟩
      · exact ⟨2, by simp [keepsIdx]⟩
      · exact ⟨1, by simp [keepsIdx]⟩
      · exact ⟨0, by simp [keepsIdx]⟩
    obtain ⟨ki, hkim⟩ := hki
    have hk := List.all_eq_true.mp hf (ja, jb, ki) hkim
    simp only [kidOK,Bool.or_eq_true] at hk
    have ndp : ((p.1::p.2.1::p.2.2).map W).Nodup := (perm.map W).nodup_iff.mpr ndW
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
    have nk : (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).Nodup := by
      have n1 := kept_nd jb (W p.2.1) _ ndp.2.2 ndp.2.1
      have n2 : W p.1 ∉ kept jb (W p.2.1) (p.2.2.map W) := by
        cases jb
        · exact ndp.1.2
        · simp only [kept,ite_true,List.mem_cons,not_or]
          exact ndp.1
      refine List.nodup_cons.mpr ⟨?_,kept_nd ja _ _ n1 n2⟩
      intro hm
      apply fresh
      rw [←hW]
      have sub : W (nb o p.1 p.2.1) ∈ (p.1::p.2.1::p.2.2).map W := by
        rcases mem_kept hm with h | h
        · rw [h]; simp
        · rcases mem_kept h with h | h
          · rw [h]; simp
          · simp [h]
      exact (perm.map W).mem_iff.mp sub
    rcases hk with ((hk | hk) | hk) | hk
    · exfalso
      rw [Nat.blt_eq] at hk
      have : k < p.2.2.length + (bl ja + bl jb) := hk
      omega
    · obtain ⟨ch,_,hch⟩ := List.any_eq_true.mp hk
      have hi := (Bool.and_eq_true _ _ |>.mp hch).2
      let i := ch.2
      change hintOK u k nextN nextAt t p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb i = true at hi
      unfold hintOK at hi
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^128 := by
        intro x hx
        have hx' : x = nb o p.1 p.2.1 ∨ x ∈ s := by
          unfold kidN at hx
          rw [mem_ins] at hx
          rcases hx with hx | hx
          · exact Or.inl hx
          · right
            rw [pm]
            cases ja <;> cases jb <;> simp only [Bool.cond_true,Bool.cond_false,mem_ins] at hx <;> tauto
        rcases hx' with rfl | hx'
        · have l1 : p.1 < 2^128 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^128 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^128 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
          unfold nb
          cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
            first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
        · exact lt x hx'
      have nd' : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).Nodup := by
        apply List.dedup_eq_self.mp
        apply (List.dedup_sublist _).eq_of_length
        have c1 : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).toFinset.card = (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).length := by
          rw [kid_fin,List.toFinset_card_of_nodup nk]
        rw [List.card_toFinset] at c1
        rw [c1,List.length_map]
        have il : ∀ (z : Nat) (l : List Nat), (ins z l).length = l.length + 1 := by
          intro z l
          induction l with
          | nil => rfl
          | cons x xs ih =>
            unfold ins
            cases Nat.ble z x
            · rw [Bool.cond_false,List.length_cons,ih,List.length_cons]
            · rfl
        unfold kidN kidW
        cases ja <;> cases jb <;> simp [kept,il]
      cases h1 : Nat.blt i 2000
      · rw [h1,Bool.cond_false] at hi
        cases h2 : Nat.blt i 10000
        · rw [h2,Bool.cond_false] at hi
          cases h3 : Nat.blt i 30000
          · rw [h3,Bool.cond_false] at hi
            simp only [Bool.and_eq_true, Nat.blt_eq] at hi
            obtain ⟨⟨hpi, hnj⟩, he⟩ := hi
            rw [←kid_fin]
            cases hpl : (t.permAt ((i - 30000) % t.nPerms)).isEmpty
            · rw [hpl, Bool.cond_false] at he
              apply perm_sound (t.permAt ((i - 30000) % t.nPerms)) (ht.p _ hpi)
              have : (((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map (permN (t.permAt ((i - 30000) % t.nPerms)))).map W).toFinset = ((nextAt ((i - 30000) / t.nPerms)).map W).toFinset := by
                rw [←beqL_ok he]
                ext v
                simp only [List.mem_toFinset,List.mem_map,mem_sortN]
              rw [this]
              exact hn _ hnj
            · rw [hpl, Bool.cond_true] at he
              rw [beqL_ok he]
              exact hn _ hnj
          · rw [h3,Bool.cond_true] at hi
            simp only [Bool.and_eq_true, Nat.blt_eq] at hi
            obtain ⟨hlt_kc, hkc⟩ := hi
            have hall := List.all_eq_true.mp (ht.kc _ hlt_kc)
            rw [←kid_fin]
            cases hkl : t.kcAt (i - 10000) with
            | nil => rw [hkl] at hkc; cases hkc
            | cons e0 l1 =>
              cases l1 with
              | nil => rw [hkl] at hkc; cases hkc
              | cons e1 l2 =>
                cases l2 with
                | nil => rw [hkl] at hkc; cases hkc
                | cons e2 l3 =>
                  cases l3 with
                  | nil =>
                    rw [hkl] at hkc hall
                    simp only [kcCheck, Bool.and_eq_true] at hkc
                    have sz := Nat.eq_of_beq_eq_true hkc.1
                    have he0 := ht.k e0 (Nat.blt_eq.mp (hall e0 (by simp)))
                    have he1 := ht.k e1 (Nat.blt_eq.mp (hall e1 (by simp)))
                    have he2 := ht.k e2 (Nat.blt_eq.mp (hall e2 (by simp)))
                    cases u
                    · exact kwK3_sound nd' sz sub he0 he1 he2 hkc.2
                    · exact kwU1_sound nd' sz sub he0 he1 he2 hkc.2
                  | cons e3 l4 =>
                    cases l4 with
                    | nil => rw [hkl] at hkc; cases hkc
                    | cons e4 l5 =>
                      cases l5 with
                      | nil => rw [hkl] at hkc; cases hkc
                      | cons e5 l6 =>
                        cases l6 with
                        | nil =>
                          rw [hkl] at hkc hall
                          simp only [kcCheck, Bool.and_eq_true, Bool.not_eq_true'] at hkc
                          obtain ⟨⟨hu, hlen⟩, hk4⟩ := hkc
                          have sz := Nat.eq_of_beq_eq_true hlen
                          have he0 := ht.k e0 (Nat.blt_eq.mp (hall e0 (by simp)))
                          have he1 := ht.k e1 (Nat.blt_eq.mp (hall e1 (by simp)))
                          have he2 := ht.k e2 (Nat.blt_eq.mp (hall e2 (by simp)))
                          have he3 := ht.k e3 (Nat.blt_eq.mp (hall e3 (by simp)))
                          have he4 := ht.k e4 (Nat.blt_eq.mp (hall e4 (by simp)))
                          have he5 := ht.k e5 (Nat.blt_eq.mp (hall e5 (by simp)))
                          subst hu
                          exact kwK4_sound nd' sz sub he0 he1 he2 he3 he4 he5 hk4
                        | cons _ _ => rw [hkl] at hkc; cases hkc
        · rw [h2,Bool.cond_true] at hi
          simp only [Bool.and_eq_true, Nat.blt_eq] at hi
          obtain ⟨⟨hlt_kw, hlen⟩, hkw⟩ := hi
          rw [←kid_fin]
          have sz := Nat.eq_of_beq_eq_true hlen
          cases u
          · exact kw_sound nd' sz sub (t.kwAt (i - 2000)) (ht.k _ hlt_kw) hkw
          · exact kwU0_sound nd' sz sub (t.kwAt (i - 2000)) (ht.k _ hlt_kw) hkw
      · rw [h1,Bool.cond_true] at hi
        simp only [Bool.and_eq_true, Nat.blt_eq] at hi
        exact cut_sound (ht.c _ hi.1) (opk ho4) nk hi.2
    · obtain ⟨c, hc, hce⟩ := pCutEval_sound hk
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
      have hlt : i < t.nCuts := Nat.blt_eq.mp (List.mem_filter.mp hi).2
      exact cut_sound (ht.c i hlt) (opk ho4) nk hce
    · exact sepFast_sound b.lt ht.s hk
  have rp : (((s.map W).erase (W a)).erase (W c)).Perm (p.2.2.map W) := by
    have e : (W a :: W c :: p.2.2.map W).Perm (s.map W) := by
      rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact perm.map W
      · exact (List.Perm.swap _ _ _).trans (perm.map W)
    have e1 := e.erase (W a)
    rw [List.erase_cons_head] at e1
    have e2 := e1.erase (W c)
    rw [List.erase_cons_head] at e2
    exact e2.symm
  have lenr : (((s.map W).erase (W a)).erase (W c)).length = p.2.2.length := by
    rw [rp.length_eq,List.length_map]
  have fits : p.2.2.length + (bl ka + bl kb) ≤ k := by
    have h := hlen
    unfold childTwo at h
    cases ka <;> cases kb <;> simp [kept,lenr] at h <;> simp [bl] <;> omega
  rw [Nat.add_sub_cancel]
  rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have r := core d ka kb hd (W_nb _ _ _) fits
    have e : (childTwo (s.map W) (W p.1) (W p.2.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).toFinset := by
      unfold childTwo kidW
      rw [W_nb]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff]
    rw [e]
    exact r
  · have hfl := flip_flip hd
    have r := core (flipOp d) kb ka hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) (by omega)
    have e : (childTwo (s.map W) (W p.2.1) (W p.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb (flipOp d) p.1 p.2.1) kb ka).toFinset := by
      unfold childTwo kidW
      rw [W_nb,bin_flip hd]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff] <;> tauto
    rw [e]
    exact r
theorem levelStepF {u R T E t k nextN nextAt curN} {curSt : Nat → List Nat} {curH : Nat → List Nat}
    (hB : baseOK T R E = true) (ht : FTabsP u R T t)
    (hI : LevelNF u T k nextN nextAt)
    (h : ∀ j, 0 ≤ j → j < curN → stOKF u T t k nextN nextAt (curSt j) (curH j) = true) :
    LevelNF u T (k+1) curN curSt :=
  fun j hj => stStepF hB ht hI (h j (Nat.zero_le j) hj)
theorem lowSearchF {u R T E K curN} {curSt : Nat → List Nat} (hB : baseOK T R E = true)
    (hI : LevelNF u T K curN curSt) (h0 : 0 < curN) (heq : beqL (curSt 0) (R.map xN) = true) :
    LowN u R T (K+1) := by
  apply lowOf hB
  have h := hI 0 h0
  rw [beqL_ok heq] at h
  simpa only [rootsW,List.map_map,Function.comp_def] using h

noncomputable def swT : BTree Nat := TN (TN (TN (TN (
  TL [dup64 0xaaaaaaaaaaaaaaaa,dup64 0xcccccccccccccccc,dup64 0xf0f0f0f0f0f0f0f0,dup64 0xff00ff00ff00ff00,dup64 0xffff0000ffff0000,dup64 0x2222222222222222,dup64 0xff88ff88ff88ff88,dup64 0xffffffff00000000]) (
  TL [mk128 0xffffffffcccccccc 0xffaaffaacc88cc88,dup64 0xfff0fff0fff0fff0,mk128 0xffffffffffffffff 0xf0f0f0f0f0f0f0f0,mk128 0xffffffffffffffff 0xff00ff00ff00ff00,mk128 0xfff0fff0fff0fff0 0xfff0fff000000000,mk128 0xf0f0f0f0f0f0f0f0 0xf0f0f0f0a0a0a0a0,mk128 0xffff0000ffff0000 0xaaaa0000aaaa0000,mk128 0xffffffffffffffff 0x8888888888888888])) (TN (
  TL [dup64 0x4444444444444444,dup64 0xffffffffaaaaaaaa,dup64 0xaaaa2222aaaa2222,dup64 0xf0f0f0f0fcfcfcfc,dup64 0xffffffff0000cccc,dup64 0xaaaaaaaa,dup64 0x3333222233332222,dup64 0xfcfcfcfcfcfcfcfc]) (
  TL [dup64 0xffa0ffa0ffa0ffa0,mk128 0xffffffffffffffff 0xa0a0a0a0a0a0a0a0,dup64 0xa0a0a0a0a0a0a0a0,dup64 0xaa88aa88aa88aa88,dup64 0xeaeaeaeaeaeaeaea,dup64 0xfaf0faf0faf0faf0,dup64 0xc0c0c0c0c0c0c0c0,dup64 0xfffffffffcfcfcfc]))) (TN (TN (
  TL [dup64 0xaa00aa00aa00aa,dup64 0xe0e0e0e0e0e0e0e0,dup64 0xeeee0000eeee0000,dup64 0xeeeeeeee,dup64 0xee00ee00ee00ee,dup64 0x22222222,dup64 0xffaaffaaffaaffaa,dup64 0xffffff00ffffff00]) (
  TL [dup64 0xecececececececec,mk128 0xffffffffffffffff 0xcc00cc00cc00cc00,dup64 0xeecceecceecceecc,dup64 0xeac0eac0eac0eac0,mk128 0xffffffffffffffff 0xcc88cc88cc88cc88,mk128 0xffffffffffffffff 0xa8a8a8a8a8a8a8a8,dup64 0xa8a8a8a8a8a8a8a8,mk128 0xffffffffffffffff 0xffaaffaaffaaffaa])) (
  TL [dup64 0xffaa0000ffaa0000,dup64 0xff000000ff000000,dup64 0xff000000ff0000,dup64 0xaaaa0000aaaa0000,dup64 0x5555000055550000,dup64 0xeeeeaaaaeeeeaaaa,dup64 0xffaaaaaaffaaaaaa,dup64 0xaaaaaa00aaaaaa00]))) (TN (TN (TN (
  TL [dup64 0xffffffff88888888,dup64 0xffff8888ffff8888,dup64 0xeeeeeeeeeeeeeeee,dup64 0xfafafafafafafafa,dup64 0xffffccccffffcccc,dup64 0xcccccccc,dup64 0xffffffffcccccccc,dup64 0xfffffffff0f0f0f0]) (
  TL [mk128 0xffffffffffffffff 0xffffffff88888888,dup64 0xffff0000cccc0000,dup64 0xffffffffff00ff00,dup64 0xee00ee00ee00ee00,mk128 0xeeeeeeeeeeeeeeee 0,dup64 0xeeeeeeee00000000,dup64 0xeee0eee0eee0eee0,mk128 0xeeeeeeeeeeeeeeee 0xeeeeeeee00000000])) (TN (
  TL [dup64 0xffffaaaaffffaaaa,dup64 0xffffaaaa,dup64 0xfcfcfcfc,dup64 0xcc00cc00cc00cc,mk128 0xffffffffffffffff 0,dup64 0xfff0f0f0fff0f0f0,dup64 0xcccc0000cccc,dup64 0xffffaa00ffffaa00]) (
  TL [mk128 0xffffffffffffffff 0xcccccccccccccccc,mk128 0xaaaaaaaaaaaaaaaa 0x8888888888888888,dup64 0xfaaafaaafaaafaaa,mk128 0xffffffffffffffff 0xf000f000f000f000,dup64 0xaaa0aaa0aaa0aaa0,dup64 0xaaaaaaaaaa00aa00,mk128 0xaaaaaaaaaaaaaaaa 0xaaaaaaaa00000000,dup64 0xf000f000f000f000]))) (TN (TN (
  TL [dup64 0xff0aff0aff0aff0a,dup64 0xaaaa8888aaaa8888,dup64 0xfffff0f0fffff0f0,dup64 0xfafac8c8fafac8c8,dup64 0xaaeeaaeeaaeeaaee,dup64 0x8888888888888888,dup64 0x7070707070707070,dup64 0xf4f4f4f4f4f4f4f4]) (
  TL [mk128 0xfcfcfcfcfcfcfcfc 0xa8a8a8a8a8a8a8a8,mk128 0xffffffffffffffff 0xaaaaaaaa88888888,dup64 0xaaaaaaaa88888888,mk128 0xffffffffcccccccc 0xaaaaaaaa88888888,mk128 0xffffffffffffffff 0xffffffffcccccccc,dup64 0xfffff0f0fcfcf0f0,mk128 0xffffffffff00ff00 0xf0f0f0f0f000f000,dup64 0xf8f8f8f8f8f8f8f8])) (
  TL [dup64 0xaa00aa00aa00aa00,dup64 0x5500550055005500,dup64 0xaaaa0000aaaa,dup64 0xcccc0000cccc0000,dup64 0x3333000033330000,dup64 0xff000000ff00,mk128 0xffffffffffffffff 0xaaaaaaaaaaaaaaaa,mk128 0xffffffffffffffff 0xffffffff00000000])))
noncomputable def swAt (i : Nat) : Nat := swT.get 0 i

def s28_T : Nat := dup64 0xeaa8eaa8eaa8eaa8
def s28_R : List Nat := [0, 1, 2, 3]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
def s28_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s28_Y : ∀ i < 0, SliceN true s28_R s28_T (s28_zAt i) := by omega
noncomputable def s28_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s28_cutAt (i : Nat) : CutV := mkCutF true s28_zAt (s28_cAt i)
noncomputable def s28_kwT : BTree KwD := 
  TL [(14,1,10,5,6,9),(14,1,12,3,6,9),(14,1,12,3,10,5),(9,6,8,7,1,14),(5,10,4,11,1,14),(3,12,2,13,1,14)]
noncomputable def s28_kwAt (i : Nat) : KwD := s28_kwT.get (0,0,0,0,0,0) i
noncomputable def s28_kcAt (_ : Nat) : List Nat := []
def s28_permAt (_ : Nat) : List Nat := []
noncomputable def s28_t : FTabs := ⟨0, s28_cutAt, [(3,8),(14,16384),(5,32),(9,512)], 6, s28_kwAt, 0, s28_kcAt, 0, s28_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_W : FTabsP true s28_R s28_T s28_t :=
  ⟨cutsGoodF s28_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s28_T (s28_kwAt j)) 6 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s28_kcAt j).all (fun e => Nat.blt e 6)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s28_T (s28_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s28_st4 (_ : Nat) : List Nat := []
theorem s28_I4 : LevelNF true s28_T 4 0 s28_st4 := by intro j hj; omega
noncomputable def s28_stT5 : BTree (Nat × Nat) := 
  TL [(0x4003002001,0)]
noncomputable def s28_st5 (i : Nat) : List Nat := getW swAt (s28_stT5.get (0,0) i)
noncomputable def s28_hT5 : BTree (List Nat) := 
  TL [[0,0xfa400403e8800,0xfa800c03e9802,0xfac01403ea804]]
noncomputable def s28_h5 (i : Nat) : List Nat := s28_hT5.get [] i
noncomputable def s28_chk5 (j : Nat) : Bool := stOKF true s28_T s28_t 4 0 s28_st4 (s28_st5 j) (s28_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_C5 : sp s28_chk5 1 0 := span_ok (by decide +kernel)
theorem s28_I5 : LevelNF true s28_T 5 1 s28_st5 := levelStepF s28_B s28_W s28_I4 s28_C5
theorem s28_L : LowN true s28_R s28_T 6 := lowSearchF s28_B s28_I5 (by omega) (by decide +kernel)

def s27_T : Nat := dup64 0xeeeaeac8eeeaeac8
def s27_R : List Nat := [0, 1, 2, 3, 4]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,1,17)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
theorem s27_S0 : SliceN true s27_R s27_T (dup64 0xf0f0f0f0f0f0f0f,6,[0, 1, 3, 4]) := mkSlice (w:=0) s27_B s28_B s28_L (by decide +kernel)
def s27_zAt : Nat → SliceD
  | 0 => (dup64 0xf0f0f0f0f0f0f0f,6,[0,1,3,4])
  | _ => (0,0,[])
theorem s27_Y : ∀ i < 1, SliceN true s27_R s27_T (s27_zAt i) := by
  intro i hi; interval_cases i
  · exact s27_S0
noncomputable def s27_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s27_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s27_cT.get (0,[]) i
noncomputable def s27_cutAt (i : Nat) : CutV := mkCutF true s27_zAt (s27_cAt i)
noncomputable def s27_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s27_kcAt (_ : Nat) : List Nat := []
def s27_permAt (_ : Nat) : List Nat := []
noncomputable def s27_t : FTabs := ⟨1, s27_cutAt, [(3,8),(6,64),(9,512),(17,131072),(26,67108864),(13,8192),(14,16384),(22,4194304),(21,2097152)], 0, s27_kwAt, 0, s27_kcAt, 0, s27_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_W : FTabsP true s27_R s27_T s27_t :=
  ⟨cutsGoodF s27_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s27_T (s27_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s27_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s27_T (s27_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s27_st5 (_ : Nat) : List Nat := []
theorem s27_I5 : LevelNF true s27_T 5 0 s27_st5 := by intro j hj; omega
noncomputable def s27_stT6 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,0)]
noncomputable def s27_st6 (i : Nat) : List Nat := getW swAt (s27_stT6.get (0,0) i)
noncomputable def s27_hT6 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s27_h6 (i : Nat) : List Nat := s27_hT6.get [] i
noncomputable def s27_chk6 (j : Nat) : Bool := stOKF true s27_T s27_t 5 0 s27_st5 (s27_st6 j) (s27_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C6 : sp s27_chk6 1 0 := span_ok (by decide +kernel)
theorem s27_I6 : LevelNF true s27_T 6 1 s27_st6 := levelStepF s27_B s27_W s27_I5 s27_C6
theorem s27_L : LowN true s27_R s27_T 7 := lowSearchF s27_B s27_I6 (by omega) (by decide +kernel)

def s3_T : Nat := dup64 0xeac8eac8eac8eac8
def s3_R : List Nat := [0, 1, 2, 3]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s3_Y : ∀ i < 0, SliceN true s3_R s3_T (s3_zAt i) := by omega
noncomputable def s3_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s3_cutAt (i : Nat) : CutV := mkCutF true s3_zAt (s3_cAt i)
noncomputable def s3_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s3_kcAt (_ : Nat) : List Nat := []
def s3_permAt (_ : Nat) : List Nat := []
noncomputable def s3_t : FTabs := ⟨0, s3_cutAt, [(3,8),(6,64),(9,512)], 0, s3_kwAt, 0, s3_kcAt, 0, s3_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s3_W : FTabsP true s3_R s3_T s3_t :=
  ⟨cutsGoodF s3_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s3_T (s3_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s3_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s3_T (s3_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s3_st2 (_ : Nat) : List Nat := []
theorem s3_I2 : LevelNF true s3_T 2 0 s3_st2 := by intro j hj; omega
noncomputable def s3_stT3 : BTree (Nat × Nat) := 
  TL [(0x4003002001,0)]
noncomputable def s3_st3 (i : Nat) : List Nat := getW swAt (s3_stT3.get (0,0) i)
noncomputable def s3_hT3 : BTree (List Nat) := 
  TL [[]]
noncomputable def s3_h3 (i : Nat) : List Nat := s3_hT3.get [] i
noncomputable def s3_chk3 (j : Nat) : Bool := stOKF true s3_T s3_t 2 0 s3_st2 (s3_st3 j) (s3_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s3_C3 : sp s3_chk3 1 0 := span_ok (by decide +kernel)
theorem s3_I3 : LevelNF true s3_T 3 1 s3_st3 := levelStepF s3_B s3_W s3_I2 s3_C3
theorem s3_L : LowN true s3_R s3_T 4 := lowSearchF s3_B s3_I3 (by omega) (by decide +kernel)

def s35_T : Nat := dup64 0xeeeeeeeaeeeaecc8
def s35_R : List Nat := [0, 1, 2, 3, 4, 5]
def s35_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,2,10),(4,1,17),(5,1,33)]
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
theorem s35_S0 : SliceN true s35_R s35_T (dup64 0xf0f0f0f0f0f0f0f,7,[0, 1, 3, 4, 5]) := mkSlice (w:=0) s35_B s27_B s27_L (by decide +kernel)
theorem s35_S1 : SliceN true s35_R s35_T (dup64 0xff00ff00ff00ff,7,[0, 1, 2, 4, 5]) := mkSlice (w:=0) s35_B s27_B s27_L (by decide +kernel)
theorem s35_S2 : SliceN true s35_R s35_T (dup64 0xffff0000ffff,7,[1, 0, 5, 2, 3]) := mkSlice (w:=0) s35_B s27_B s27_L (by decide +kernel)
theorem s35_S3 : SliceN true s35_R s35_T (dup64 0xffffffff,7,[1, 0, 4, 2, 3]) := mkSlice (w:=0) s35_B s27_B s27_L (by decide +kernel)
theorem s35_S4 : SliceN true s35_R s35_T (dup64 65535,6,[1, 0, 2, 3]) := mkSlice (w:=0) s35_B s28_B s28_L (by decide +kernel)
theorem s35_S5 : SliceN true s35_R s35_T (dup64 0xf000f000f000f,6,[0, 1, 4, 5]) := mkSlice (w:=0) s35_B s28_B s28_L (by decide +kernel)
theorem s35_S6 : SliceN true s35_R s35_T (dup64 0xf0f00000f0f,4,[0, 1, 3, 5]) := mkSlice (w:=0) s35_B s3_B s3_L (by decide +kernel)
theorem s35_S7 : SliceN true s35_R s35_T (dup64 0xf0f0f0f,4,[0, 1, 3, 4]) := mkSlice (w:=0) s35_B s3_B s3_L (by decide +kernel)
def s35_zAt : Nat → SliceD
  | 0 => (dup64 0xf0f0f0f0f0f0f0f,7,[0,1,3,4,5])
  | 1 => (dup64 0xff00ff00ff00ff,7,[0,1,2,4,5])
  | 2 => (dup64 0xffff0000ffff,7,[1,0,5,2,3])
  | 3 => (dup64 0xffffffff,7,[1,0,4,2,3])
  | 4 => (dup64 65535,6,[1,0,2,3])
  | 5 => (dup64 0xf000f000f000f,6,[0,1,4,5])
  | 6 => (dup64 0xf0f00000f0f,4,[0,1,3,5])
  | 7 => (dup64 0xf0f0f0f,4,[0,1,3,4])
  | _ => (0,0,[])
theorem s35_Y : ∀ i < 8, SliceN true s35_R s35_T (s35_zAt i) := by
  intro i hi; interval_cases i
  · exact s35_S0
  · exact s35_S1
  · exact s35_S2
  · exact s35_S3
  · exact s35_S4
  · exact s35_S5
  · exact s35_S6
  · exact s35_S7
noncomputable def s35_cT : BTree (Nat × List (Nat × Nat × Nat)) := TN (TN (TN (
  TL [(0,[(2,0,1)]),(0,[(0,0,1)]),(1,[]),(1,[(2,0,1)]),(2,[]),(2,[(3,0,1)]),(3,[]),(3,[(3,0,1)])]) (
  TL [(2,[(1,1,3)]),(3,[(1,1,3)]),(4,[]),(2,[(0,0,1),(1,5,3)]),(0,[(0,0,1),(1,5,3)]),(0,[(1,1,4)]),(5,[(1,1,3)]),(4,[(1,1,2)])])) (TN (
  TL [(0,[(1,0,1)]),(2,[(2,0,1)]),(2,[(1,0,1)]),(4,[(1,0,1)]),(3,[(2,0,1)]),(1,[(1,0,1)]),(0,[(3,0,1)]),(5,[(1,0,1)])]) (
  TL [(1,[(1,0,3)]),(1,[(2,0,4)]),(0,[(1,0,3),(2,5,4)]),(1,[(1,0,3),(2,5,4)]),(5,[(1,0,2),(2,4,3)]),(0,[(2,0,4)]),(5,[(2,0,3)])]))) (TN (TN (
  TL [(0,[(0,0,1),(1,5,4)]),(1,[(0,0,1),(1,5,4)]),(4,[(0,0,1)]),(5,[(0,0,1),(1,4,3)]),(5,[(0,0,1)]),(6,[]),(7,[]),(0,[])]) (
  TL [(0,[(2,1,4)]),(3,[(1,0,3)]),(5,[(2,1,3)]),(4,[(1,0,2)]),(0,[(2,1,3),(1,5,4)]),(1,[(2,1,3),(1,5,4)]),(5,[(2,1,2),(1,4,3)]),(2,[(2,1,4)])])) (
  TL [(0,[(1,0,1),(2,5,4)]),(1,[(1,0,1),(2,5,4)]),(5,[(1,0,1),(2,4,3)]),(5,[(3,0,1)]),(4,[(3,0,1)]),(5,[(2,0,1)]),(4,[(2,0,1)]),(5,[])]))
noncomputable def s35_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s35_cT.get (0,[]) i
noncomputable def s35_cutAt (i : Nat) : CutV := mkCutF true s35_zAt (s35_cAt i)
noncomputable def s35_kwT : BTree KwD := TN (TN (TN (TN (
  TL [(13,2,9,6,5,10),(50,1,34,17,18,33),(13,34,9,38,12,3),(13,34,12,3,5,42),(13,2,5,10,9,6),(13,34,5,42,12,3),(13,34,12,3,9,38),(50,5,48,7,34,21)]) (
  TL [(13,18,12,3,9,22),(13,18,5,26,12,3),(13,2,5,10,4,3),(3,4,2,13,1,14),(10,5,0,7,2,13),(3,4,2,21,1,22),(10,5,2,13,0,7),(6,1,4,3,2,13)])) (
  TL [(3,8,2,13,1,14),(6,9,0,11,2,13),(25,34,16,35,9,50),(41,18,9,50,32,19),(17,34,1,50,0,35),(3,8,2,25,1,26),(50,1,32,3,34,17),(33,18,1,50,0,19)])) (TN (TN (
  TL [(13,18,12,3,5,26),(13,2,9,6,12,3),(3,12,2,13,1,14),(6,9,4,11,2,13),(50,9,48,11,34,25),(50,9,18,41,48,11),(13,18,12,19,9,22),(13,18,5,26,12,19)]) (
  TL [(13,18,9,22,5,26),(13,34,9,38,5,42),(17,2,18,3,1,50),(50,1,2,17,18,3),(3,18,1,50,2,17),(17,34,16,35,1,50),(50,5,34,21,18,37),(3,8,2,13,1,10)])) (
  TL [(21,34,20,35,5,50),(37,18,5,50,36,19),(10,5,8,7,2,13),(13,2,5,10,12,3),(25,34,24,35,9,50),(41,18,9,50,40,19),(3,20,2,21,1,22),(50,1,48,3,34,17)]))) (TN (TN (TN (
  TL [(50,5,18,37,48,7),(6,9,5,10,2,13),(10,5,2,13,9,6),(50,5,48,3,34,21),(50,5,18,37,48,3),(50,9,48,3,34,25),(50,9,18,41,48,3),(13,18,9,22,12,3)]) (
  TL [(13,2,1,6,5,10),(50,1,18,33,48,3),(50,5,48,3,34,17),(50,5,34,17,18,37),(50,9,48,3,34,17),(50,9,34,17,18,41),(13,2,12,3,9,6),(13,34,9,6,5,42)])) (
  TL [(3,8,2,41,1,42),(50,1,16,3,18,33),(3,4,2,37,1,38),(38,9,4,11,34,13),(42,5,34,13,8,7),(50,1,18,33,34,17),(50,1,34,17,0,3),(50,1,0,3,18,33)])) (TN (TN (
  TL [(13,34,12,35,9,38),(13,34,5,42,12,35),(13,34,5,42,9,50),(13,18,5,26,9,50),(3,34,2,33,1,50),(50,1,34,3,2,33),(33,2,1,50,34,3),(13,2,9,6,8,3)]) (
  TL [(50,9,34,25,18,41),(10,5,2,13,8,7),(3,40,2,41,1,42),(13,18,9,22,5,50)])) (
  TL [(17,34,1,50,16,35),(22,9,20,11,18,13),(26,5,18,13,24,7),(3,36,2,37,1,38),(50,1,48,3,18,33),(33,18,1,50,32,19),(38,9,36,11,34,13),(42,5,34,13,40,7)])))
noncomputable def s35_kwAt (i : Nat) : KwD := s35_kwT.get (0,0,0,0,0,0) i
noncomputable def s35_kcT : BTree (List Nat) := TN (TN (TN (
  TL [[2,3,4],[5,6,0],[6,0,5],[7,1,8],[9,0,10],[11,1,12],[13,1,14],[15,16,4]]) (
  TL [[55,1,73],[74,75,12],[76,77,14],[78,0,51],[22,80,23],[24,81,25],[24,81,51],[78,81,25]])) (TN (
  TL [[39,40,41],[18,19,17],[39,42,41],[43,0,44],[45,46,47],[48,1,49],[18,50,51],[52,1,53]]) (
  TL [[7,86,73],[57,80,89],[22,80,51]]))) (TN (TN (
  TL [[17,18,19],[20,1,21],[22,0,23],[24,0,25],[28,29,30],[31,32,33],[34,1,35],[36,37,38]]) (
  TL [[82,83,84],[85,1,61],[48,86,61],[85,86,49],[31,87,33],[55,86,8],[55,88,21],[19,0,89]])) (
  TL [[54,55,56],[57,0,58],[59,60,61],[62,0,63],[64,0,65],[66,67,68],[36,69,38],[70,71,72]]))
noncomputable def s35_kcAt (i : Nat) : List Nat := s35_kcT.get [] i
def s35_permAt : Nat → List Nat
  | 0 => []
  | 1 => [4]
  | 2 => [2]
  | 3 => [2,4]
  | 4 => [0,3,4,2,3]
  | 5 => [0,3,4,2,3,2]
  | 6 => [0,2,3,4,2,3]
  | 7 => [0,2,3,4,2,3,2]
  | _ => []
noncomputable def s35_t : FTabs := ⟨55, s35_cutAt, [(6,64),(3,8),(13,8192),(10,1024),(17,131072),(33,0x200000000),(50,0x4000000000000),(38,0x4000000000),(22,4194304),(21,2097152),(37,0x2000000000),(42,0x40000000000),(26,67108864),(41,0x20000000000),(25,33554432),(19,524288),(35,0x800000000),(7,128),(11,2048),(49,0x2000000000000),(14,16384),(45,0x200000000000),(58,0x400000000000000)], 92, s35_kwAt, 51, s35_kcAt, 8, s35_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s35_W : FTabsP true s35_R s35_T s35_t :=
  ⟨cutsGoodF s35_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s35_T (s35_kwAt j)) 92 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s35_kcAt j).all (fun e => Nat.blt e 92)) 51 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s35_T (s35_permAt j)) 8 0 = true) i (Nat.zero_le i) hi⟩
def s35_st5 (_ : Nat) : List Nat := []
theorem s35_I5 : LevelNF true s35_T 5 0 s35_st5 := by intro j hj; omega
noncomputable def s35_stT6 : BTree (Nat × Nat) := TN (
  TL [(0x5007003002006,8),(0x5007003002001,9),(0xa004003002001,9),(0x500400c00300b,32781),(0x400c00300b00e,32773),(0x500400300b001,65551),(0x400300b01100e,32773),(0x4013012002001,8)]) (
  TL [(0x3002001015014,5),(0x4003002001016,65541),(0x5017003002006,32792),(0x5019003002006,8),(0x400300200101a,32795),(0x401c003002001,32773),(0x500300201d001,32792)])
noncomputable def s35_st6 (i : Nat) : List Nat := getW swAt (s35_stT6.get (0,0) i)
noncomputable def s35_hT6 : BTree (List Nat) := TN (
  TL [[0,4098048],[0,4098048],[0,4098048],[0,4151816],[0,4100612],[7,4153857],[0,0xfa281c03e9204],[14]]) (
  TL [[],[1],[],[0,4098048],[4101,0xfa881403ef203],[0x7025003024,0xfbc83c03f5a0d,4102673],[5,0xfb2c2803f1307]])
noncomputable def s35_h6 (i : Nat) : List Nat := s35_hT6.get [] i
noncomputable def s35_chk6 (j : Nat) : Bool := stOKF true s35_T s35_t 5 0 s35_st5 (s35_st6 j) (s35_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s35_C6_0 : sp s35_chk6 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s35_C6_1 : sp s35_chk6 7 8 := span_ok (by decide +kernel)
theorem s35_C6 : sp s35_chk6 15 0 := (range_split s35_C6_0 s35_C6_1)
theorem s35_I6 : LevelNF true s35_T 6 15 s35_st6 := levelStepF s35_B s35_W s35_I5 s35_C6
noncomputable def s35_stT7 : BTree (Nat × Nat) := TN (TN (TN (
  TL [(0x400300201e006,32773),(0x4003002001006,32773),(0x400300200101e,36869),(0x5004003002001,9),(0x400200101e01f,32773),(0x400300200101e,0x801b005),(0x400300b001006,32773),(0x500400300b001,32781)]) (
  TL [(0x4028003002001,0x8029005),(0x28003002001026,0x8005004),(0x400300200102a,5),(0x400300200102b,32773),(0x400300201d001,32773),(0x300200102c026,0x8005004),(0x4003002001026,65541)])) (
  TL [(0x4003002001016,32773),(0x4003001021006,32773),(0x400c003002006,32773),(0x400300102100e,32773),(0x4003002001006,0x801b005),(0x5004003002001,61474),(0x400300200101a,32773),(0x400c003002001,0x800d005)])) (TN (
  TL [(0x400300b00100e,32773),(0x400b012002001,32773),(0x300b002001014,20484),(0x4003002001014,5),(0x400300b002001,0x801b005),(0x400300200101e,32773),(0x400300b002001,32773),(0x4020003002001,32773)]) (
  TL [(0xc00300200100e,0x8005004),(0x5004003002001,65551),(0x4003002001023,32773),(0x4024003002001,32773),(0x5004003002001,37),(0x300200101100e,0x8005004),(0x300200100e026,20484),(0x4003002001027,32773)]))
noncomputable def s35_st7 (i : Nat) : List Nat := getW swAt (s35_stT7.get (0,0) i)
noncomputable def s35_hT7 : BTree (List Nat) := TN (TN (TN (
  TL [[8193,0xfa201803e8801,0xfa471c03e8807,0xfa20203a99a07,0xea6282003e91c8,0xfa202803e8809],[0x1006005003004001,32775,0xfa200403e8800,4098054],[0xa00900b,0xfa200403e8800,0xfa20083a9ac01,0xea7680803e91c2,0xfa200c1388c02,0xea7280c03e91c3,0xfa20101389403,0x4e270103aa0a04,4098054],[0xc00b00a009,0x4e2a60003e8800,0xfa40043a9ab80,0xfa200c03e9002,0xfa401403e8804,0xfa201c03e9006,0xfa802803e8808,0xfa603003ea00b,0xfa203803e980d],[0xf00e00d00c002,0x4e2c80003e89c0,0xfa201c03e8806,0x4e2e82003e8808,0x4e3082403e8809,0xfa2028138cc09,0x4e330281388a0a,4098059],[0xb00e00500d001,0xfbe80c03eca02,0xfb201403f4204,4104710],[69633,0xfa201003e8800,0xfa201803e8805,0xfa402003e9007,0xfa203003e880b,0xfa203803e880d],[0x12014013,0xea9270403e8bc0,0xea967083aabac1,0xfa200c3aaaac2,0xfa201803e8804,0xfa2a2003e8807,0xfa2a2803e8a89,0xeab863c3aad18c,4099026]]) (
  TL [[172081,0x100605003e8b12,0xfa4c6c03e8814],[0x7032001,0xfa400c03f5202,0xfb0c0c03e8a03,0xfb0c6003e8b16],[0x3503403300b023,0xfb000803e8801,0xfa201403ec003,0xfa401c03e9006,0xfa402803e9009],[0x100702c02b001029,0x2a005003,0xfa200003e9000,0xfb001c03ec005,0xfd0a2c03ec28a,4145166],[0x101100301c018016,0x7005001,0xfa400403e93c0,0xfa4a1c03e9283,0xfa4a20139eb07,0xfa40241397308,0x4e5ec2403ecac9,0xfb0b2803e900a,0xfa40301391b0a,0xeb4474c3ad09d2],[28675,0x105680003e8800,0xfd2c1003e9400,0x105886803f2b0c],[0x100f023001007037,45110,0xeaf2b043ad29c1,0xfb001403ec002,0xfb002803ec007,0x104003803f628b]])) (
  TL [[0x500300101d008,0xfa200403e8800,0xfc400c03ec002,0xfa201803e8805,0xfa2a3803e880a,0xeaf664c3abc991],[0,0x4e2a80003e8800,0xfa201003e8801,0xfa201803e8805],[122881,0xfa4a0403e9000,0xfa401803e9002,0xfa4f2c03e9007,0xeb087383ac19cd],[0x1f015007,0xfa200403e8ac0,0xeb1c81003e8804,0xfa201803e8805,0xfa2a3803e880a],[0xe005001,0xeaf4c1003eca02,0xeb0682003ec805],[0xb023007,0xfa201403e8800,0xfa663403e8809,0xfa604003ea38d,0xfa205003e8bd2,20486420],[0x100500300100200b,7,0xfa200403e8800,0xfb070803e8802,0xfa200c1399202,0x4e6680c03f21c3,0x4e5a81003e8804,0x4e2681403e8805,0xfa202403e8806,0xeb2264003e8a8d,61643154],[20481,0xfd683c3aa4a00,0xfc084c03ec210,0xfa20503acc914,4101140]])) (TN (
  TL [[0x15008014,0xfa2f0403e8800,0x4e3a81003e8804,0xfa2f1803e8805,0xeac6b1c3aa89c7,0xeac2b203aa99c8,0xfa202c03e8a8a,0xfa2a3403e880c,4098702],[0x1017018011,0xfa2f0803e8800,0xfa202403e8bc7,0xfa2f2c03e880a,0xfa2a3c138f40b,0xfa2040138fb0f,0x4e40c403ab4910,0xead444403e8811,20515601],[0x1a019014,0xfa201803e8801,0xfa402003e8807,0xfa202c03e9009,0xfa203c03e880e,0xfa4b3c139090f,0xfa20403ab9b0f,0xfa4b401391910,0xfa20443ab8b10,0x4e4ac441392111],[0x1b01a019014,0xfa200403e8800,0xfb090803e8942,0xfb090c03e8943,0xfa201403e8804,0xfa401c03e9006,0xfa402403e8808,0xfa202c03e900a,0xfb203803ec80d],[0xb00e00500d001,0xeab48283aafa02,0xfc6c3803f1b0d,0xfa284003ecb0f,0xfb2c4403ecb10],[0x100500d003002001,7,0xfa200403e8800,0x4e2c80803e8802,0x4e2e80c03e8803,0x4e5a81003e8804,0x4e2681403e8805,4098054],[0x1012014013016011,1,0xfa2f0403e8800,0xfa2a2c03e8bc6,0xfa2a30138f30b,0xfa2a34139730c,0xfa2a381397b0d,20519694],[0x100201100101c017,28677,0xfa400403e9000,0xfa4f2c03e9286,0x4e60c3c03e928f,0xfb2b4003ec1d0,4112401]]) (
  TL [[0x7021001,0xfa500003ec200,0xfa400c03ec202,0xfb0c0c03e8a03,0xeaa281c03e9205,4147992],[0x1001023007027026,11,0xeb0ae003aac980,0xeb2421003f6001,0xfa66143abca84,0xfd0a180410385,0xfd0f3403f400a,4145812],[0x1007003001006005,29,0xfa200403e8800,0xfa400c03e9002,0xfa401c03e8806,4100104],[0x102c02b00102a029,0x26005003007,0xfa400803ec001,0xfb0a1403e8802,0xfd002803f4286,4113355],[0x2f02e02d00b023,0x4e7260003e8800,0xfa40043ac6b80,0xfa201003e9002,0xfa401803e9005,0xfa603403ea00b],[167984,0xfb080003e8800,0xfb080403e9400,0xfa481403e9401,0xfa302003f1208,0xeac283403e8a09],[0xb023007,0x4e4680003e8800,0xfa201803e8802,0xfca02403ec008,0xfa202c03e880a],[0x1003002006005001,118791,0xfa400803e8801,0xfa201803e9003]]))
noncomputable def s35_h7 (i : Nat) : List Nat := s35_hT7.get [] i
noncomputable def s35_chk7 (j : Nat) : Bool := stOKF true s35_T s35_t 6 15 s35_st6 (s35_st7 j) (s35_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s35_C7_0 : sp s35_chk7 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s35_C7_1 : sp s35_chk7 8 8 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s35_C7_2 : sp s35_chk7 8 16 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s35_C7_3 : sp s35_chk7 8 24 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s35_C7_4 : sp s35_chk7 7 32 := span_ok (by decide +kernel)
theorem s35_C7 : sp s35_chk7 39 0 := (range_split s35_C7_0 (range_split s35_C7_1 (range_split s35_C7_2 (range_split s35_C7_3 s35_C7_4))))
theorem s35_I7 : LevelNF true s35_T 7 39 s35_st7 := levelStepF s35_B s35_W s35_I6 s35_C7
noncomputable def s35_stT8 : BTree (Nat × Nat) := 
  TL [(0x400300200101e,32773),(0x400300b002001,32773),(0x4003002001006,32773),(0x400c003002001,32773),(0x400300200100e,32773),(0x4028003002001,32773),(0x4003002001026,32773),(0x5004003002001,32795)]
noncomputable def s35_st8 (i : Nat) : List Nat := getW swAt (s35_stT8.get (0,0) i)
noncomputable def s35_hT8 : BTree (List Nat) := 
  TL [[0x100301000d00200b,28677,0xea62e0003e8b40,0xfa2d043a9cbc0,0xea7af043a9ab81,0xea8e60803e9002,0xea9e808138a002,0xfa400c3aa8b82,0x4e3400c3aa2983,0xeaa6e0c3aa6a03,0xea8461003e8804,0xea94810138d804,0xfa20143aaab84,0x4e380143aa0985,0xeaace143aa4a05,0x4e2a01803e8806,0xea6ae183a98ac6,0xfa402003e9007,0xfa202803e8809,0xfa403003e900b,0xfa203803e880d,0xeab45443aac950,0xeab854c3aad952],[0x1010016014013011,0x18007005003,0x4e2a00003e8800,0xeacaf003ab0a80,0xea7ae0403e8b41,0xfa40083ab2bc1,0xeaeeb083ab69c2,0xeade70c03e9003,0xfa20103abaac3,0xfa2d1803e8805,0xeac2f183a9cb86,0xfa402003e9007,0xead272403e8809,0xfa20283ab92c9,0xeae2b283ab51ca,0xfa252c3abc88b,0xfa492c13911cb,0x4e4cb2c3ac3a8b,0xeaf62303ac7b0b,0x4e4e73003e894c,0xeb0aa3003e924c,0xeb1ac3013942cc,0xfa20343abe88d,0xeb04a3413949cd,0xeb14c3413952cd,0xfa20383abf08e,0xeb02a3813959ce,0xeb12c3813962ce,0xeb245443ac8950,0xeb2854c3ac9952],[0x101e008004006001,29,0xea62e0003e8b40,0xfa25043accbc0,0xeb427043ab0981,0x4e4c00803e9002,0x4e5000c03e9003,0xeb5a71003e8804,0xfa20143ad92c4,0xeb62b143ad71c5,0xea6231803e8806,0xeb72e183ab0986,0xfa401c3adebc6,0xeb9eb1c3ae09c7,0xeb8672003e9008,0xfa20243ae6ac8,0xfa402c03e880a,0xfa203403e900c,0xeba254003e880e,0xeba65483ae9151,61776211],[0x102100d020010001,163874,0xeada70003e9000,0x4e62a043ae0ac0,0xfb001403ec804,0xfa401c3aef986,0x4e4461c3af2887,0x4e68e1c3adba87,0xebe49243af4949,0xebe29283af514a,0xebfe7341398bcb,0xfb20403b001ce,0xfb0044139a810,20557841],[0x2b02900b023007,0x4e3800003e8800,0xec04f0013961c0,0xec1270803f4002,0xfc400c139bac2,0x4e70b0c3b059c3,0xec24810139a184,0xfa2018139a185,0xeb92e183ab8986,0xec3691c3af8947,0xec329203af9948,0xfd002c3b10a8a,0x4e6863803f100c],[0x102c01002000d001,42,0xebbe60403e9000,0x4e2820803e9002,0x4e4ca081391182,0xec625103b16b82,0xec645143b1d244,0x4e74a183b1ca45,0xfd002803f4009,0x4e74a3c139d3cb,0xfd00403b22b0f,0xec94b40139d9d0,0x4e7874403f4011,62016209],[0x103603200b023007,55,0x4e3800403e8801,0xeb62b043b2a9c1,0x4e7c00803ec002,0x4e7e00c03ec003,0xfa201813a0185,0xfb002003ec007,0xec7252c13a018a,0xec765303b2da4b,0xec42a383b2ca4c,0xecc664c3b30991],[0x100d023005020001,0xe01000b,0xeb225003aac840,0xebaad003ae8a40,0xecc4a0c3aff981,0xfb201013a0804,0x4e84e10139a984,0xebf46203b33a86,0xfb202413a1809,20568073]]
noncomputable def s35_h8 (i : Nat) : List Nat := s35_hT8.get [] i
noncomputable def s35_chk8 (j : Nat) : Bool := stOKF true s35_T s35_t 7 39 s35_st7 (s35_st8 j) (s35_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s35_C8 : sp s35_chk8 8 0 := span_ok (by decide +kernel)
theorem s35_I8 : LevelNF true s35_T 8 8 s35_st8 := levelStepF s35_B s35_W s35_I7 s35_C8
noncomputable def s35_stT9 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,8)]
noncomputable def s35_st9 (i : Nat) : List Nat := getW swAt (s35_stT9.get (0,0) i)
noncomputable def s35_hT9 : BTree (List Nat) := 
  TL [[0x1020007010005003,35,0xea725003a98840,0xea8ad003aa0a40,0xeaae9043aa4941,0xeaaa9083aa5942,0xeac490c3aae943,0xeac29103aaf144,0xeace9143aac945,0xeaca9183aad946,0xeaa491c3aa6947,0xeaa29203aa7148,0xead452c3ab494a,0xead85343ab594c]]
noncomputable def s35_h9 (i : Nat) : List Nat := s35_hT9.get [] i
noncomputable def s35_chk9 (j : Nat) : Bool := stOKF true s35_T s35_t 8 8 s35_st8 (s35_st9 j) (s35_h9 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s35_C9 : sp s35_chk9 1 0 := span_ok (by decide +kernel)
theorem s35_I9 : LevelNF true s35_T 9 1 s35_st9 := levelStepF s35_B s35_W s35_I8 s35_C9
theorem s35_L : LowN true s35_R s35_T 10 := lowSearchF s35_B s35_I9 (by omega) (by decide +kernel)

def s0_T : Nat := mk128 0xeeeeeee0eeeceee0 0xeeeaeee0eca8eca0
def s0_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def s0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,2,10),(4,3,19),(5,6,38),(6,6,70)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
theorem s0_S0 : SliceN true s0_R s0_T (dup64 0xffff0000ffff0000,10,[0, 1, 3, 6, 2, 5]) := mkSlice (w:=16) s0_B s35_B s35_L (by decide +kernel)
def s0_zAt : Nat → SliceD
  | 0 => (dup64 0xffff0000ffff0000,10,[0,1,3,6,2,5])
  | _ => (0,0,[])
theorem s0_Y : ∀ i < 1, SliceN true s0_R s0_T (s0_zAt i) := by
  intro i hi; interval_cases i
  · exact s0_S0
noncomputable def s0_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s0_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s0_cT.get (0,[]) i
noncomputable def s0_cutAt (i : Nat) : CutV := mkCutF true s0_zAt (s0_cAt i)
noncomputable def s0_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s0_kcAt (_ : Nat) : List Nat := []
def s0_permAt (_ : Nat) : List Nat := []
noncomputable def s0_t : FTabs := ⟨1, s0_cutAt, [(5,32),(10,1024),(19,524288),(38,0x4000000000),(70,mk128 64 0),(41,0x20000000000),(73,mk128 512 0),(49,0x2000000000000),(7,128),(37,0x2000000000),(69,mk128 32 0),(82,mk128 262144 0),(11,2048),(13,8192),(14,16384),(21,2097152),(26,67108864),(113,mk128 0x2000000000000 0),(114,mk128 0x4000000000000 0)], 0, s0_kwAt, 0, s0_kcAt, 0, s0_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_W : FTabsP true s0_R s0_T s0_t :=
  ⟨cutsGoodF s0_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s0_T (s0_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s0_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s0_T (s0_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s0_st9 (_ : Nat) : List Nat := []
theorem s0_I9 : LevelNF true s0_T 9 0 s0_st9 := by intro j hj; omega
noncomputable def s0_stT10 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,184328)]
noncomputable def s0_st10 (i : Nat) : List Nat := getW swAt (s0_stT10.get (0,0) i)
noncomputable def s0_hT10 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s0_h10 (i : Nat) : List Nat := s0_hT10.get [] i
noncomputable def s0_chk10 (j : Nat) : Bool := stOKF true s0_T s0_t 9 0 s0_st9 (s0_st10 j) (s0_h10 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C10 : sp s0_chk10 1 0 := span_ok (by decide +kernel)
theorem s0_I10 : LevelNF true s0_T 10 1 s0_st10 := levelStepF s0_B s0_W s0_I9 s0_C10
theorem s0_L : LowN true s0_R s0_T 11 := lowSearchF s0_B s0_I10 (by omega) (by decide +kernel)

def s26_T : Nat := dup64 0xeee0eae0ece0a8a0
def s26_R : List Nat := [0, 1, 2, 3, 4, 5]
def s26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11),(4,6,22),(5,6,38)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
theorem s26_S0 : SliceN true s26_R s26_T (dup64 0xff00ff00ff00ff00,7,[0, 1, 4, 2, 5]) := mkSlice (w:=8) s26_B s27_B s27_L (by decide +kernel)
def s26_zAt : Nat → SliceD
  | 0 => (dup64 0xff00ff00ff00ff00,7,[0,1,4,2,5])
  | _ => (0,0,[])
theorem s26_Y : ∀ i < 1, SliceN true s26_R s26_T (s26_zAt i) := by
  intro i hi; interval_cases i
  · exact s26_S0
noncomputable def s26_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s26_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s26_cT.get (0,[]) i
noncomputable def s26_cutAt (i : Nat) : CutV := mkCutF true s26_zAt (s26_cAt i)
noncomputable def s26_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s26_kcAt (_ : Nat) : List Nat := []
def s26_permAt (_ : Nat) : List Nat := []
noncomputable def s26_t : FTabs := ⟨1, s26_cutAt, [(5,32),(11,2048),(22,4194304),(38,0x4000000000),(41,0x20000000000),(26,67108864),(7,128),(21,2097152),(37,0x2000000000),(13,8192),(57,0x200000000000000),(58,0x400000000000000)], 0, s26_kwAt, 0, s26_kcAt, 0, s26_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s26_W : FTabsP true s26_R s26_T s26_t :=
  ⟨cutsGoodF s26_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s26_T (s26_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s26_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s26_T (s26_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s26_st6 (_ : Nat) : List Nat := []
theorem s26_I6 : LevelNF true s26_T 6 0 s26_st6 := by intro j hj; omega
noncomputable def s26_stT7 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,8)]
noncomputable def s26_st7 (i : Nat) : List Nat := getW swAt (s26_stT7.get (0,0) i)
noncomputable def s26_hT7 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s26_h7 (i : Nat) : List Nat := s26_hT7.get [] i
noncomputable def s26_chk7 (j : Nat) : Bool := stOKF true s26_T s26_t 6 0 s26_st6 (s26_st7 j) (s26_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s26_C7 : sp s26_chk7 1 0 := span_ok (by decide +kernel)
theorem s26_I7 : LevelNF true s26_T 7 1 s26_st7 := levelStepF s26_B s26_W s26_I6 s26_C7
theorem s26_L : LowN true s26_R s26_T 8 := lowSearchF s26_B s26_I7 (by omega) (by decide +kernel)

def s66_T : Nat := dup64 0xeee0eae0ece0a8a0
def s66_R : List Nat := [0, 1, 2, 3, 4, 5]
def s66_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11),(4,6,22),(5,6,38)]
theorem s66_B : baseOK s66_T s66_R s66_E = true := by decide +kernel
theorem s66_L : LowN false s66_R s66_T 8 := lower_down s26_L

def s11_T : Nat := dup64 0xa888a080a888a080
def s11_R : List Nat := [0, 1, 2, 3, 4]
def s11_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,5,13),(4,3,19)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s11_Y : ∀ i < 0, SliceN true s11_R s11_T (s11_zAt i) := by omega
noncomputable def s11_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s11_cutAt (i : Nat) : CutV := mkCutF true s11_zAt (s11_cAt i)
noncomputable def s11_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s11_kcAt (_ : Nat) : List Nat := []
def s11_permAt (_ : Nat) : List Nat := []
noncomputable def s11_t : FTabs := ⟨0, s11_cutAt, [(7,128),(13,8192),(19,524288)], 0, s11_kwAt, 0, s11_kcAt, 0, s11_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s11_W : FTabsP true s11_R s11_T s11_t :=
  ⟨cutsGoodF s11_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s11_T (s11_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s11_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s11_T (s11_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s11_st3 (_ : Nat) : List Nat := []
theorem s11_I3 : LevelNF true s11_T 3 0 s11_st3 := by intro j hj; omega
noncomputable def s11_stT4 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,0)]
noncomputable def s11_st4 (i : Nat) : List Nat := getW swAt (s11_stT4.get (0,0) i)
noncomputable def s11_hT4 : BTree (List Nat) := 
  TL [[]]
noncomputable def s11_h4 (i : Nat) : List Nat := s11_hT4.get [] i
noncomputable def s11_chk4 (j : Nat) : Bool := stOKF true s11_T s11_t 3 0 s11_st3 (s11_st4 j) (s11_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s11_C4 : sp s11_chk4 1 0 := span_ok (by decide +kernel)
theorem s11_I4 : LevelNF true s11_T 4 1 s11_st4 := levelStepF s11_B s11_W s11_I3 s11_C4
theorem s11_L : LowN true s11_R s11_T 5 := lowSearchF s11_B s11_I4 (by omega) (by decide +kernel)

def s51_T : Nat := dup64 0xa888a080a888a080
def s51_R : List Nat := [0, 1, 2, 3, 4]
def s51_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,5,13),(4,3,19)]
theorem s51_B : baseOK s51_T s51_R s51_E = true := by decide +kernel
theorem s51_L : LowN false s51_R s51_T 5 := lower_down s11_L

def s43_T : Nat := dup64 0xeac8eac8eac8eac8
def s43_R : List Nat := [0, 1, 2, 3]
def s43_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s43_B : baseOK s43_T s43_R s43_E = true := by decide +kernel
theorem s43_L : LowN false s43_R s43_T 4 := lower_down s3_L

def s75_T : Nat := dup64 0xeeeeeeeaeeeaecc8
def s75_R : List Nat := [0, 1, 2, 3, 4, 5]
def s75_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,2,10),(4,1,17),(5,1,33)]
theorem s75_B : baseOK s75_T s75_R s75_E = true := by decide +kernel
theorem s75_L : LowN false s75_R s75_T 10 := lower_down s35_L

def s29_T : Nat := dup64 0xeaa8c888eaa8c888
def s29_R : List Nat := [0, 1, 2, 3, 4]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,5,21)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
theorem s29_S0 : SliceN true s29_R s29_T (dup64 0xffff0000ffff0000,6,[0, 1, 2, 3]) := mkSlice (w:=16) s29_B s28_B s28_L (by decide +kernel)
def s29_zAt : Nat → SliceD
  | 0 => (dup64 0xffff0000ffff0000,6,[0,1,2,3])
  | _ => (0,0,[])
theorem s29_Y : ∀ i < 1, SliceN true s29_R s29_T (s29_zAt i) := by
  intro i hi; interval_cases i
  · exact s29_S0
noncomputable def s29_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s29_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s29_cT.get (0,[]) i
noncomputable def s29_cutAt (i : Nat) : CutV := mkCutF true s29_zAt (s29_cAt i)
noncomputable def s29_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s29_kcAt (_ : Nat) : List Nat := []
def s29_permAt (_ : Nat) : List Nat := []
noncomputable def s29_t : FTabs := ⟨1, s29_cutAt, [(3,8),(14,16384),(21,2097152),(25,33554432),(7,128),(11,2048),(19,524288)], 0, s29_kwAt, 0, s29_kcAt, 0, s29_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_W : FTabsP true s29_R s29_T s29_t :=
  ⟨cutsGoodF s29_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s29_T (s29_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s29_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s29_T (s29_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s29_st5 (_ : Nat) : List Nat := []
theorem s29_I5 : LevelNF true s29_T 5 0 s29_st5 := by intro j hj; omega
noncomputable def s29_stT6 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,0)]
noncomputable def s29_st6 (i : Nat) : List Nat := getW swAt (s29_stT6.get (0,0) i)
noncomputable def s29_hT6 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s29_h6 (i : Nat) : List Nat := s29_hT6.get [] i
noncomputable def s29_chk6 (j : Nat) : Bool := stOKF true s29_T s29_t 5 0 s29_st5 (s29_st6 j) (s29_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C6 : sp s29_chk6 1 0 := span_ok (by decide +kernel)
theorem s29_I6 : LevelNF true s29_T 6 1 s29_st6 := levelStepF s29_B s29_W s29_I5 s29_C6
theorem s29_L : LowN true s29_R s29_T 7 := lowSearchF s29_B s29_I6 (by omega) (by decide +kernel)

def s69_T : Nat := dup64 0xeaa8c888eaa8c888
def s69_R : List Nat := [0, 1, 2, 3, 4]
def s69_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,5,21)]
theorem s69_B : baseOK s69_T s69_R s69_E = true := by decide +kernel
theorem s69_L : LowN false s69_R s69_T 7 := lower_down s29_L

def s2_T : Nat := dup64 0xfeeefaeafeeefaea
def s2_R : List Nat := [0, 1, 2, 3, 4]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,4,12),(4,2,18)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s2_Y : ∀ i < 0, SliceN true s2_R s2_T (s2_zAt i) := by omega
noncomputable def s2_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s2_cutAt (i : Nat) : CutV := mkCutF true s2_zAt (s2_cAt i)
noncomputable def s2_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s2_kcAt (_ : Nat) : List Nat := []
def s2_permAt (_ : Nat) : List Nat := []
noncomputable def s2_t : FTabs := ⟨0, s2_cutAt, [(6,64),(1,2),(12,4096),(18,262144),(3,8),(5,32),(9,512),(17,131072)], 0, s2_kwAt, 0, s2_kcAt, 0, s2_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s2_W : FTabsP true s2_R s2_T s2_t :=
  ⟨cutsGoodF s2_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s2_T (s2_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s2_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s2_T (s2_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s2_st3 (_ : Nat) : List Nat := []
theorem s2_I3 : LevelNF true s2_T 3 0 s2_st3 := by intro j hj; omega
noncomputable def s2_stT4 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,0)]
noncomputable def s2_st4 (i : Nat) : List Nat := getW swAt (s2_stT4.get (0,0) i)
noncomputable def s2_hT4 : BTree (List Nat) := 
  TL [[]]
noncomputable def s2_h4 (i : Nat) : List Nat := s2_hT4.get [] i
noncomputable def s2_chk4 (j : Nat) : Bool := stOKF true s2_T s2_t 3 0 s2_st3 (s2_st4 j) (s2_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s2_C4 : sp s2_chk4 1 0 := span_ok (by decide +kernel)
theorem s2_I4 : LevelNF true s2_T 4 1 s2_st4 := levelStepF s2_B s2_W s2_I3 s2_C4
theorem s2_L : LowN true s2_R s2_T 5 := lowSearchF s2_B s2_I4 (by omega) (by decide +kernel)

def s31_T : Nat := dup64 0xeac8e0c0eac8e0c0
def s31_R : List Nat := [0, 1, 2, 3, 4]
def s31_E : List (Nat × Nat × Nat) := [(0,12,13),(1,4,6),(2,2,6),(3,5,13),(4,3,19)]
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
def s31_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s31_Y : ∀ i < 0, SliceN true s31_R s31_T (s31_zAt i) := by omega
noncomputable def s31_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s31_cutAt (i : Nat) : CutV := mkCutF true s31_zAt (s31_cAt i)
noncomputable def s31_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s31_kcAt (_ : Nat) : List Nat := []
def s31_permAt (_ : Nat) : List Nat := []
noncomputable def s31_t : FTabs := ⟨0, s31_cutAt, [(6,64),(13,8192),(19,524288),(7,128)], 0, s31_kwAt, 0, s31_kcAt, 0, s31_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s31_W : FTabsP true s31_R s31_T s31_t :=
  ⟨cutsGoodF s31_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s31_T (s31_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s31_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s31_T (s31_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s31_st3 (_ : Nat) : List Nat := []
theorem s31_I3 : LevelNF true s31_T 3 0 s31_st3 := by intro j hj; omega
noncomputable def s31_stT4 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,0)]
noncomputable def s31_st4 (i : Nat) : List Nat := getW swAt (s31_stT4.get (0,0) i)
noncomputable def s31_hT4 : BTree (List Nat) := 
  TL [[]]
noncomputable def s31_h4 (i : Nat) : List Nat := s31_hT4.get [] i
noncomputable def s31_chk4 (j : Nat) : Bool := stOKF true s31_T s31_t 3 0 s31_st3 (s31_st4 j) (s31_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s31_C4 : sp s31_chk4 1 0 := span_ok (by decide +kernel)
theorem s31_I4 : LevelNF true s31_T 4 1 s31_st4 := levelStepF s31_B s31_W s31_I3 s31_C4
theorem s31_L : LowN true s31_R s31_T 5 := lowSearchF s31_B s31_I4 (by omega) (by decide +kernel)

def s37_T : Nat := dup64 0xeac8eac0eac8eac0
def s37_R : List Nat := [0, 1, 2, 3, 4]
def s37_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,3,19)]
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
def s37_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s37_Y : ∀ i < 0, SliceN true s37_R s37_T (s37_zAt i) := by omega
noncomputable def s37_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s37_cutAt (i : Nat) : CutV := mkCutF true s37_zAt (s37_cAt i)
noncomputable def s37_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s37_kcAt (_ : Nat) : List Nat := []
def s37_permAt (_ : Nat) : List Nat := []
noncomputable def s37_t : FTabs := ⟨0, s37_cutAt, [(6,64),(9,512),(19,524288),(7,128)], 0, s37_kwAt, 0, s37_kcAt, 0, s37_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s37_W : FTabsP true s37_R s37_T s37_t :=
  ⟨cutsGoodF s37_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s37_T (s37_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s37_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s37_T (s37_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s37_st3 (_ : Nat) : List Nat := []
theorem s37_I3 : LevelNF true s37_T 3 0 s37_st3 := by intro j hj; omega
noncomputable def s37_stT4 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,0)]
noncomputable def s37_st4 (i : Nat) : List Nat := getW swAt (s37_stT4.get (0,0) i)
noncomputable def s37_hT4 : BTree (List Nat) := 
  TL [[]]
noncomputable def s37_h4 (i : Nat) : List Nat := s37_hT4.get [] i
noncomputable def s37_chk4 (j : Nat) : Bool := stOKF true s37_T s37_t 3 0 s37_st3 (s37_st4 j) (s37_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s37_C4 : sp s37_chk4 1 0 := span_ok (by decide +kernel)
theorem s37_I4 : LevelNF true s37_T 4 1 s37_st4 := levelStepF s37_B s37_W s37_I3 s37_C4
theorem s37_L : LowN true s37_R s37_T 5 := lowSearchF s37_B s37_I4 (by omega) (by decide +kernel)

def s19_T : Nat := dup64 0xeeeaeee0eeeaeee0
def s19_R : List Nat := [0, 1, 2, 3, 4]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,1,17)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
theorem s19_S0 : SliceN true s19_R s19_T (dup64 0xf0f0f0f0f0f0f0f,4,[0, 3, 1, 4]) := mkSlice (w:=0) s19_B s3_B s3_L (by decide +kernel)
def s19_zAt : Nat → SliceD
  | 0 => (dup64 0xf0f0f0f0f0f0f0f,4,[0,3,1,4])
  | _ => (0,0,[])
theorem s19_Y : ∀ i < 1, SliceN true s19_R s19_T (s19_zAt i) := by
  intro i hi; interval_cases i
  · exact s19_S0
noncomputable def s19_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s19_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s19_cT.get (0,[]) i
noncomputable def s19_cutAt (i : Nat) : CutV := mkCutF true s19_zAt (s19_cAt i)
noncomputable def s19_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s19_kcAt (_ : Nat) : List Nat := []
def s19_permAt (_ : Nat) : List Nat := []
noncomputable def s19_t : FTabs := ⟨1, s19_cutAt, [(5,32),(6,64),(9,512),(17,131072),(10,1024)], 0, s19_kwAt, 0, s19_kcAt, 0, s19_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s19_W : FTabsP true s19_R s19_T s19_t :=
  ⟨cutsGoodF s19_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s19_T (s19_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s19_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s19_T (s19_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s19_st3 (_ : Nat) : List Nat := []
theorem s19_I3 : LevelNF true s19_T 3 0 s19_st3 := by intro j hj; omega
noncomputable def s19_stT4 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,0)]
noncomputable def s19_st4 (i : Nat) : List Nat := getW swAt (s19_stT4.get (0,0) i)
noncomputable def s19_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s19_h4 (i : Nat) : List Nat := s19_hT4.get [] i
noncomputable def s19_chk4 (j : Nat) : Bool := stOKF true s19_T s19_t 3 0 s19_st3 (s19_st4 j) (s19_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s19_C4 : sp s19_chk4 1 0 := span_ok (by decide +kernel)
theorem s19_I4 : LevelNF true s19_T 4 1 s19_st4 := levelStepF s19_B s19_W s19_I3 s19_C4
theorem s19_L : LowN true s19_R s19_T 5 := lowSearchF s19_B s19_I4 (by omega) (by decide +kernel)

def s33_T : Nat := dup64 0xeee0eac0eee0eac0
def s33_R : List Nat := [0, 1, 2, 3, 4]
def s33_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,5,21)]
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
def s33_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s33_Y : ∀ i < 0, SliceN true s33_R s33_T (s33_zAt i) := by omega
noncomputable def s33_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s33_cutAt (i : Nat) : CutV := mkCutF true s33_zAt (s33_cAt i)
noncomputable def s33_kwT : BTree KwD := 
  TL [(21,10,17,14,5,26),(26,5,24,7,18,13),(21,10,20,11,5,26),(21,10,20,11,17,14)]
noncomputable def s33_kwAt (i : Nat) : KwD := s33_kwT.get (0,0,0,0,0,0) i
noncomputable def s33_kcAt (_ : Nat) : List Nat := []
def s33_permAt (_ : Nat) : List Nat := []
noncomputable def s33_t : FTabs := ⟨0, s33_cutAt, [(6,64),(9,512),(21,2097152),(26,67108864),(7,128),(11,2048),(13,8192),(14,16384),(22,4194304),(25,33554432)], 4, s33_kwAt, 0, s33_kcAt, 0, s33_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s33_W : FTabsP true s33_R s33_T s33_t :=
  ⟨cutsGoodF s33_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s33_T (s33_kwAt j)) 4 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s33_kcAt j).all (fun e => Nat.blt e 4)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s33_T (s33_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s33_st5 (_ : Nat) : List Nat := []
theorem s33_I5 : LevelNF true s33_T 5 0 s33_st5 := by intro j hj; omega
noncomputable def s33_stT6 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,0)]
noncomputable def s33_st6 (i : Nat) : List Nat := getW swAt (s33_stT6.get (0,0) i)
noncomputable def s33_hT6 : BTree (List Nat) := 
  TL [[0,0xfa400403e8800,0xfa400c03e8802,0xfa201403e9804,0xfa601c03ea006,0xfa802403e9008]]
noncomputable def s33_h6 (i : Nat) : List Nat := s33_hT6.get [] i
noncomputable def s33_chk6 (j : Nat) : Bool := stOKF true s33_T s33_t 5 0 s33_st5 (s33_st6 j) (s33_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s33_C6 : sp s33_chk6 1 0 := span_ok (by decide +kernel)
theorem s33_I6 : LevelNF true s33_T 6 1 s33_st6 := levelStepF s33_B s33_W s33_I5 s33_C6
theorem s33_L : LowN true s33_R s33_T 7 := lowSearchF s33_B s33_I6 (by omega) (by decide +kernel)

def s36_T : Nat := dup64 0xeeeaeac8eee0eac0
def s36_R : List Nat := [0, 1, 2, 3, 4, 5]
def s36_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,5,21),(5,3,35)]
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
theorem s36_S0 : SliceN true s36_R s36_T (dup64 0xcccccccccccccccc,5,[2, 0, 3, 4, 5]) := mkSlice (w:=2) s36_B s2_B s2_L (by decide +kernel)
theorem s36_S1 : SliceN true s36_R s36_T (dup64 0xf0f0f0f0f0f0f0f,7,[0, 3, 1, 4, 5]) := mkSlice (w:=0) s36_B s29_B s29_L (by decide +kernel)
theorem s36_S2 : SliceN true s36_R s36_T (dup64 0xff00ff00ff00ff,5,[0, 1, 2, 4, 5]) := mkSlice (w:=0) s36_B s31_B s31_L (by decide +kernel)
theorem s36_S3 : SliceN true s36_R s36_T (dup64 0xffff0000ffff,5,[0, 1, 2, 3, 5]) := mkSlice (w:=0) s36_B s37_B s37_L (by decide +kernel)
theorem s36_S4 : SliceN true s36_R s36_T (dup64 0xffff0000ffff0000,5,[0, 1, 2, 3, 5]) := mkSlice (w:=16) s36_B s19_B s19_L (by decide +kernel)
theorem s36_S5 : SliceN true s36_R s36_T (dup64 0xffffffff,7,[0, 1, 2, 3, 4]) := mkSlice (w:=0) s36_B s33_B s33_L (by decide +kernel)
theorem s36_S6 : SliceN true s36_R s36_T (dup64 0xffffffff00000000,7,[0, 1, 2, 3, 4]) := mkSlice (w:=32) s36_B s27_B s27_L (by decide +kernel)
theorem s36_S7 : SliceN true s36_R s36_T (dup64 0xc0c0c0c0c0c0c0c,4,[0, 3, 4, 5]) := mkSlice (w:=2) s36_B s3_B s3_L (by decide +kernel)
theorem s36_S8 : SliceN true s36_R s36_T (dup64 0xffff00000000,4,[0, 1, 2, 3]) := mkSlice (w:=32) s36_B s3_B s3_L (by decide +kernel)
theorem s36_S9 : SliceN true s36_R s36_T (dup64 0xff00ff00000000,4,[0, 1, 2, 4]) := mkSlice (w:=32) s36_B s3_B s3_L (by decide +kernel)
theorem s36_S10 : SliceN true s36_R s36_T (dup64 0xf0f00000f0f0000,4,[0, 3, 1, 5]) := mkSlice (w:=16) s36_B s3_B s3_L (by decide +kernel)
theorem s36_S11 : SliceN true s36_R s36_T (dup64 0xff000000ff0000,4,[0, 2, 1, 5]) := mkSlice (w:=16) s36_B s3_B s3_L (by decide +kernel)
def s36_zAt : Nat → SliceD
  | 0 => (dup64 0xcccccccccccccccc,5,[2,0,3,4,5])
  | 1 => (dup64 0xf0f0f0f0f0f0f0f,7,[0,3,1,4,5])
  | 2 => (dup64 0xff00ff00ff00ff,5,[0,1,2,4,5])
  | 3 => (dup64 0xffff0000ffff,5,[0,1,2,3,5])
  | 4 => (dup64 0xffff0000ffff0000,5,[0,1,2,3,5])
  | 5 => (dup64 0xffffffff,7,[0,1,2,3,4])
  | 6 => (dup64 0xffffffff00000000,7,[0,1,2,3,4])
  | 7 => (dup64 0xc0c0c0c0c0c0c0c,4,[0,3,4,5])
  | 8 => (dup64 0xffff00000000,4,[0,1,2,3])
  | 9 => (dup64 0xff00ff00000000,4,[0,1,2,4])
  | 10 => (dup64 0xf0f00000f0f0000,4,[0,3,1,5])
  | 11 => (dup64 0xff000000ff0000,4,[0,2,1,5])
  | _ => (0,0,[])
theorem s36_Y : ∀ i < 12, SliceN true s36_R s36_T (s36_zAt i) := by
  intro i hi; interval_cases i
  · exact s36_S0
  · exact s36_S1
  · exact s36_S2
  · exact s36_S3
  · exact s36_S4
  · exact s36_S5
  · exact s36_S6
  · exact s36_S7
  · exact s36_S8
  · exact s36_S9
  · exact s36_S10
  · exact s36_S11
noncomputable def s36_cT : BTree (Nat × List (Nat × Nat × Nat)) := TN (TN (TN (
  TL [(0,[]),(1,[]),(1,[(0,0,2)]),(2,[]),(3,[]),(4,[]),(5,[(0,0,1),(1,5,4)]),(6,[(0,0,1),(1,5,4)])]) (
  TL [(6,[(2,0,3)]),(1,[(3,0,1)]),(5,[(3,0,3)]),(1,[(0,0,3)]),(5,[(0,0,4)]),(5,[(1,0,4)]),(6,[(1,0,4)]),(5,[(2,0,4)])])) (TN (
  TL [(5,[(2,0,1)]),(6,[(2,0,1)]),(6,[(3,0,1)]),(5,[(3,0,1)]),(1,[(2,0,1)]),(1,[(0,0,1)]),(5,[(0,0,3),(1,5,4)]),(9,[])]) (
  TL [(5,[(1,1,4)]),(6,[(1,1,4)]),(5,[(2,1,4)]),(6,[(2,1,4)]),(5,[(3,1,4)]),(5,[(0,3,4)]),(1,[(0,1,3)]),(5,[(0,3,4),(1,5,2)])]))) (TN (TN (
  TL [(5,[(0,0,1)]),(6,[(0,0,1)]),(1,[(3,0,2)]),(7,[]),(5,[(1,0,1)]),(6,[(1,0,1)]),(5,[(1,0,1),(0,5,4)]),(8,[])]) (
  TL [(6,[(2,0,4)]),(1,[(3,0,3)]),(5,[(3,0,4)]),(5,[]),(6,[]),(5,[(0,1,4),(1,5,0)]),(5,[(0,1,4)]),(1,[(0,2,3)])])) (TN (
  TL [(10,[]),(5,[(0,0,3)]),(11,[]),(5,[(1,0,3)]),(6,[(1,0,3)]),(1,[(1,0,1)]),(5,[(1,0,3),(0,5,4)]),(5,[(2,0,3)])]) (
  TL [(5,[(1,3,4),(0,5,0)]),(5,[(1,3,4)]),(6,[(1,3,4)]),(5,[(2,3,4)]),(5,[(3,3,4)])])))
noncomputable def s36_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s36_cT.get (0,[]) i
noncomputable def s36_cutAt (i : Nat) : CutV := mkCutF true s36_zAt (s36_cAt i)
noncomputable def s36_kwT : BTree KwD := TN (TN (TN (
  TL [(21,10,17,14,5,26),(21,10,5,26,20,11),(35,12,34,13,33,14),(26,5,24,7,10,21),(11,50,10,49,3,58),(21,10,17,14,16,11),(21,10,16,11,5,26),(21,10,5,26,17,14)]) (
  TL [(21,2,20,11,5,26),(26,5,2,21,18,13),(21,10,20,11,17,14),(21,10,17,14,20,11),(21,10,20,11,1,26),(21,10,1,26,17,14)])) (
  TL [(35,20,34,21,33,22),(21,10,5,26,20,9),(35,12,33,14,34,13),(9,50,8,51,1,58),(26,5,18,13,24,7),(35,12,34,9,33,14),(26,5,24,7,18,9),(9,50,5,58,12,51)])) (TN (
  TL [(11,50,10,51,3,58),(26,5,18,13,10,21),(9,50,1,58,0,51),(35,4,34,13,33,14),(26,5,16,7,18,13),(21,10,5,26,4,11),(35,4,34,21,33,22),(26,5,8,7,10,21)]) (
  TL [(21,10,4,11,17,14),(26,5,24,7,18,13),(9,50,1,58,8,49),(21,10,20,11,5,26),(26,5,10,21,24,7),(21,10,5,26,10,21),(21,50,20,35,17,54),(25,50,17,58,24,51)]))
noncomputable def s36_kwAt (i : Nat) : KwD := s36_kwT.get (0,0,0,0,0,0) i
noncomputable def s36_kcT : BTree (List Nat) := TN (
  TL [[1,2,3],[5,6,7],[8,9,1],[10,11,12],[13,14,15],[16,3,17],[18,19,20],[21,22,23]]) (
  TL [[13,24,0],[2,25,26],[18,27,28],[16,25,31],[10,32,33],[34,0,1],[35,36,37]])
noncomputable def s36_kcAt (i : Nat) : List Nat := s36_kcT.get [] i
def s36_permAt : Nat → List Nat
  | 0 => []
  | _ => []
noncomputable def s36_t : FTabs := ⟨61, s36_cutAt, [(6,64),(9,512),(21,2097152),(35,0x800000000),(26,67108864),(7,128),(49,0x2000000000000),(11,2048),(14,16384),(25,33554432),(22,4194304),(13,8192),(38,0x4000000000),(41,0x20000000000),(58,0x400000000000000),(51,0x8000000000000),(54,0x40000000000000),(57,0x200000000000000)], 38, s36_kwAt, 15, s36_kcAt, 1, s36_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s36_W : FTabsP true s36_R s36_T s36_t :=
  ⟨cutsGoodF s36_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s36_T (s36_kwAt j)) 38 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s36_kcAt j).all (fun e => Nat.blt e 38)) 15 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s36_T (s36_permAt j)) 1 0 = true) i (Nat.zero_le i) hi⟩
def s36_st4 (_ : Nat) : List Nat := []
theorem s36_I4 : LevelNF true s36_T 4 0 s36_st4 := by intro j hj; omega
noncomputable def s36_stT5 : BTree (Nat × Nat) := 
  TL [(0x502e002001011,8)]
noncomputable def s36_st5 (i : Nat) : List Nat := getW swAt (s36_stT5.get (0,0) i)
noncomputable def s36_hT5 : BTree (List Nat) := 
  TL [[]]
noncomputable def s36_h5 (i : Nat) : List Nat := s36_hT5.get [] i
noncomputable def s36_chk5 (j : Nat) : Bool := stOKF true s36_T s36_t 4 0 s36_st4 (s36_st5 j) (s36_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s36_C5 : sp s36_chk5 1 0 := span_ok (by decide +kernel)
theorem s36_I5 : LevelNF true s36_T 5 1 s36_st5 := levelStepF s36_B s36_W s36_I4 s36_C5
noncomputable def s36_stT6 : BTree (Nat × Nat) := TN (
  TL [(0xa004003002001,8),(0x4003013002001,8),(0x5004003001021,32781),(0x400300102102f,32773),(0x30004003002001,8),(0x31004003002001,8),(0x32003002001011,32773),(0x3002001033011,32773)]) (
  TL [(0x300200103402f,32772),(0x4003002001035,32781),(0x4003036002001,32773),(0x400300200101a,32773),(0x37004003002001,32773),(0x502e004002001,8),(0x4003002001038,32773)])
noncomputable def s36_st6 (i : Nat) : List Nat := getW swAt (s36_stT6.get (0,0) i)
noncomputable def s36_hT6 : BTree (List Nat) := TN (
  TL [[0x6008007,4098048],[0xc00500101000f],[],[5],[0x6019004018017],[65567,4098050],[0,61442575],[6]]) (
  TL [[1,4157952],[0,4158468],[0x800700100402e,4098828],[0x8007006001],[0x8007005004],[0x1003801b005004,61442689],[0x39004001,4099073]])
noncomputable def s36_h6 (i : Nat) : List Nat := s36_hT6.get [] i
noncomputable def s36_chk6 (j : Nat) : Bool := stOKF true s36_T s36_t 5 1 s36_st5 (s36_st6 j) (s36_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s36_C6_0 : sp s36_chk6 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s36_C6_1 : sp s36_chk6 7 8 := span_ok (by decide +kernel)
theorem s36_C6 : sp s36_chk6 15 0 := (range_split s36_C6_0 s36_C6_1)
theorem s36_I6 : LevelNF true s36_T 6 15 s36_st6 := levelStepF s36_B s36_W s36_I5 s36_C6
noncomputable def s36_stT7 : BTree (Nat × Nat) := TN (TN (
  TL [(0x400300200101e,32773),(0x400300b002001,32773),(0x4003002001006,32773),(0x4003002001021,32773),(0x4003002001039,32773),(0x17004003002001,32773),(0x4003002001011,32773),(0x400300200103a,32773)]) (
  TL [(0x4032003002001,32773),(0x5004003002001,32792),(0x400300200103e,32773),(0x4003002001033,32773)])) (
  TL [(0x4003002001034,32773),(0x5004003002001,32809),(0x400300200103b,32773),(0x4003002001035,32773),(0x400300203c001,32773),(0x5004003002001,32781),(0x400300200102f,32773),(0x400300200103d,32773)])
noncomputable def s36_st7 (i : Nat) : List Nat := getW swAt (s36_stT7.get (0,0) i)
noncomputable def s36_hT7 : BTree (List Nat) := TN (TN (
  TL [[0x100200100a009003,0x8007006005004,0xfa200c03e8801,0xea6281003e8804,0xfa20181388c04],[0x100b00e00d00c001,0x1007006005004002,0xa008009,0xfa2b2003e8800,0x4e24c2c03eaac9,0xfa2b30138990c,0xea64434138a30c,20491021],[0x100301201100c001,0x7008005006,0xfa2e1803e8803],[0x100200100b014013,0x7006005004,0xfa200c03e8801,0xfa203003e8806,0xea68b343a999cd],[0x1002001015016004,0x100700a008005006,0x1b01801a009,0xfa2f04138b201,0x4e30808138bc01,0x4e230103a9aa04,0xfa2a3003e8808],[0x101e00200401d01c,0x6005015,0xfa202003e8802,0xfa204803e8bcf,0x4e32c483a9b112],[0x1002004021020015,24581,0xfa200c03e8801,0xfa203003e8808,0xea70f483a9b8d2],[0x100101c018022004,0x100a008005006002,0x23009007,0xfa2a2003e8bc1]]) (
  TL [[0x101003601b005004,0x100a008037002001,36871,0xfa2a083a9e982,0xfe6a1c3a9ba83,61469195],[0x103a005004019006,0x100701b00200103b,8,0xea7e21003e9b83,0xfa622003e8b84,4098057],[0x1001018006019004,0x100900700a008002,20540,0xfa2f0003f29c0,0xfa622403f23c1,4103053],[0x103d00401001b005,0x7008006002001,61457032]])) (
  TL [[0x1006025010024005,0x7008004002001,0xfa2f04138d201,0xfa600c138dc01,0xea72a3403f2809,4102802],[0x102600501901b006,0x1007004002001027,0xa008009,0xfdee2003f2803,0x4e3844003f2009,20507664],[0x100100501b019006,0x1028007008004002,41,0xfcae2403e8bc1,4161549],[0x100602b02a010005,0x100a008004002001,36871,0xfa200c03f9bc1,0xea7463403f2a89,4102162],[0x100600101002f005,0x7008004030002,0xfa2a003a9d980,0xfa202003f8284,4102162],[0x103101b00c006001,0x1007004002005032,0xa008009,0xea74e0c3a99b80,0xfa2e103a9e084,20511757],[0x100101900501b006,0x1033007008004002,52,0xfa2f0003f29c0,0xea68e1803ea986,61458569],[0x101003500c005001,28680,0xfcaf0003e89c0,0xfde62403e9803,4102802]])
noncomputable def s36_h7 (i : Nat) : List Nat := s36_hT7.get [] i
noncomputable def s36_chk7 (j : Nat) : Bool := stOKF true s36_T s36_t 6 15 s36_st6 (s36_st7 j) (s36_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s36_C7_0 : sp s36_chk7 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s36_C7_1 : sp s36_chk7 8 8 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s36_C7_2 : sp s36_chk7 4 16 := span_ok (by decide +kernel)
theorem s36_C7 : sp s36_chk7 20 0 := (range_split s36_C7_0 (range_split s36_C7_1 s36_C7_2))
theorem s36_I7 : LevelNF true s36_T 7 20 s36_st7 := levelStepF s36_B s36_W s36_I6 s36_C7
noncomputable def s36_stT8 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,8)]
noncomputable def s36_st8 (i : Nat) : List Nat := getW swAt (s36_stT8.get (0,0) i)
noncomputable def s36_hT8 : BTree (List Nat) := 
  TL [[0x2d02c00a009002,0xea645003a98840,0xea68d003a99a40,0xea6c5083a9a842,0xea70d083a9ba42,0xea7450c3a9c843,0xea78d0c3a9da43,0xea7a11c138f006,0xea7e91c3a9f147,0xea821303aa0347,0xea869303aa114c,61481804]]
noncomputable def s36_h8 (i : Nat) : List Nat := s36_hT8.get [] i
noncomputable def s36_chk8 (j : Nat) : Bool := stOKF true s36_T s36_t 7 20 s36_st7 (s36_st8 j) (s36_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s36_C8 : sp s36_chk8 1 0 := span_ok (by decide +kernel)
theorem s36_I8 : LevelNF true s36_T 8 1 s36_st8 := levelStepF s36_B s36_W s36_I7 s36_C8
theorem s36_L : LowN true s36_R s36_T 9 := lowSearchF s36_B s36_I8 (by omega) (by decide +kernel)

def s76_T : Nat := dup64 0xeeeaeac8eee0eac0
def s76_R : List Nat := [0, 1, 2, 3, 4, 5]
def s76_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,5,21),(5,3,35)]
theorem s76_B : baseOK s76_T s76_R s76_E = true := by decide +kernel
theorem s76_L : LowN false s76_R s76_T 9 := lower_down s36_L

def s30_T : Nat := dup64 0xeee0eae0eee0eae0
def s30_R : List Nat := [0, 1, 2, 3, 4]
def s30_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,10,26)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
def s30_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s30_Y : ∀ i < 0, SliceN true s30_R s30_T (s30_zAt i) := by omega
noncomputable def s30_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s30_cutAt (i : Nat) : CutV := mkCutF true s30_zAt (s30_cAt i)
noncomputable def s30_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s30_kcAt (_ : Nat) : List Nat := []
def s30_permAt (_ : Nat) : List Nat := []
noncomputable def s30_t : FTabs := ⟨0, s30_cutAt, [(5,32),(6,64),(9,512),(21,2097152),(22,4194304),(25,33554432)], 0, s30_kwAt, 0, s30_kcAt, 0, s30_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s30_W : FTabsP true s30_R s30_T s30_t :=
  ⟨cutsGoodF s30_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s30_T (s30_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s30_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s30_T (s30_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s30_st3 (_ : Nat) : List Nat := []
theorem s30_I3 : LevelNF true s30_T 3 0 s30_st3 := by intro j hj; omega
noncomputable def s30_stT4 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,0)]
noncomputable def s30_st4 (i : Nat) : List Nat := getW swAt (s30_stT4.get (0,0) i)
noncomputable def s30_hT4 : BTree (List Nat) := 
  TL [[]]
noncomputable def s30_h4 (i : Nat) : List Nat := s30_hT4.get [] i
noncomputable def s30_chk4 (j : Nat) : Bool := stOKF true s30_T s30_t 3 0 s30_st3 (s30_st4 j) (s30_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s30_C4 : sp s30_chk4 1 0 := span_ok (by decide +kernel)
theorem s30_I4 : LevelNF true s30_T 4 1 s30_st4 := levelStepF s30_B s30_W s30_I3 s30_C4
theorem s30_L : LowN true s30_R s30_T 5 := lowSearchF s30_B s30_I4 (by omega) (by decide +kernel)

def s70_T : Nat := dup64 0xeee0eae0eee0eae0
def s70_R : List Nat := [0, 1, 2, 3, 4]
def s70_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,10,26)]
theorem s70_B : baseOK s70_T s70_R s70_E = true := by decide +kernel
theorem s70_L : LowN false s70_R s70_T 5 := lower_down s30_L

def s73_T : Nat := dup64 0xeee0eac0eee0eac0
def s73_R : List Nat := [0, 1, 2, 3, 4]
def s73_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,5,21)]
theorem s73_B : baseOK s73_T s73_R s73_E = true := by decide +kernel
theorem s73_L : LowN false s73_R s73_T 7 := lower_down s33_L

def s59_T : Nat := dup64 0xeeeaeee0eeeaeee0
def s59_R : List Nat := [0, 1, 2, 3, 4]
def s59_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,1,17)]
theorem s59_B : baseOK s59_T s59_R s59_E = true := by decide +kernel
theorem s59_L : LowN false s59_R s59_T 5 := lower_down s19_L

def s32_T : Nat := dup64 0xeee0eee0eee0eac0
def s32_R : List Nat := [0, 1, 2, 3, 4, 5]
def s32_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,5,21),(5,5,37)]
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
theorem s32_S0 : SliceN true s32_R s32_T (dup64 0xffff0000ffff,7,[0, 1, 2, 3, 5]) := mkSlice (w:=0) s32_B s33_B s33_L (by decide +kernel)
def s32_zAt : Nat → SliceD
  | 0 => (dup64 0xffff0000ffff,7,[0,1,2,3,5])
  | _ => (0,0,[])
theorem s32_Y : ∀ i < 1, SliceN true s32_R s32_T (s32_zAt i) := by
  intro i hi; interval_cases i
  · exact s32_S0
noncomputable def s32_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s32_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s32_cT.get (0,[]) i
noncomputable def s32_cutAt (i : Nat) : CutV := mkCutF true s32_zAt (s32_cAt i)
noncomputable def s32_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s32_kcAt (_ : Nat) : List Nat := []
def s32_permAt (_ : Nat) : List Nat := []
noncomputable def s32_t : FTabs := ⟨1, s32_cutAt, [(6,64),(9,512),(21,2097152),(37,0x2000000000),(26,67108864),(42,0x40000000000),(7,128),(11,2048),(13,8192),(14,16384),(22,4194304),(25,33554432),(38,0x4000000000),(41,0x20000000000)], 0, s32_kwAt, 0, s32_kcAt, 0, s32_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s32_W : FTabsP true s32_R s32_T s32_t :=
  ⟨cutsGoodF s32_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s32_T (s32_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s32_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s32_T (s32_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s32_st6 (_ : Nat) : List Nat := []
theorem s32_I6 : LevelNF true s32_T 6 0 s32_st6 := by intro j hj; omega
noncomputable def s32_stT7 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,8)]
noncomputable def s32_st7 (i : Nat) : List Nat := getW swAt (s32_stT7.get (0,0) i)
noncomputable def s32_hT7 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s32_h7 (i : Nat) : List Nat := s32_hT7.get [] i
noncomputable def s32_chk7 (j : Nat) : Bool := stOKF true s32_T s32_t 6 0 s32_st6 (s32_st7 j) (s32_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s32_C7 : sp s32_chk7 1 0 := span_ok (by decide +kernel)
theorem s32_I7 : LevelNF true s32_T 7 1 s32_st7 := levelStepF s32_B s32_W s32_I6 s32_C7
theorem s32_L : LowN true s32_R s32_T 8 := lowSearchF s32_B s32_I7 (by omega) (by decide +kernel)

def s72_T : Nat := dup64 0xeee0eee0eee0eac0
def s72_R : List Nat := [0, 1, 2, 3, 4, 5]
def s72_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,5,21),(5,5,37)]
theorem s72_B : baseOK s72_T s72_R s72_E = true := by decide +kernel
theorem s72_L : LowN false s72_R s72_T 8 := lower_down s32_L

def s67_T : Nat := dup64 0xeeeaeac8eeeaeac8
def s67_R : List Nat := [0, 1, 2, 3, 4]
def s67_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,1,17)]
theorem s67_B : baseOK s67_T s67_R s67_E = true := by decide +kernel
theorem s67_L : LowN false s67_R s67_T 7 := lower_down s27_L

def s77_T : Nat := dup64 0xeac8eac0eac8eac0
def s77_R : List Nat := [0, 1, 2, 3, 4]
def s77_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,3,19)]
theorem s77_B : baseOK s77_T s77_R s77_E = true := by decide +kernel
theorem s77_L : LowN false s77_R s77_T 5 := lower_down s37_L

def s42_T : Nat := dup64 0xfeeefaeafeeefaea
def s42_R : List Nat := [0, 1, 2, 3, 4]
def s42_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,4,12),(4,2,18)]
theorem s42_B : baseOK s42_T s42_R s42_E = true := by decide +kernel
theorem s42_L : LowN false s42_R s42_T 5 := lower_down s2_L

def s68_T : Nat := dup64 0xeaa8eaa8eaa8eaa8
def s68_R : List Nat := [0, 1, 2, 3]
def s68_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s68_B : baseOK s68_T s68_R s68_E = true := by decide +kernel
theorem s68_L : LowN false s68_R s68_T 6 := lower_down s28_L

def s40_T : Nat := mk128 0xeeeeeee0eeeceee0 0xeeeaeee0eca8eca0
def s40_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def s40_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,2,10),(4,3,19),(5,6,38),(6,6,70)]
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
theorem s40_S0 : SliceN false s40_R s40_T (dup64 0xf0f0f0f0f0f0f0f,8,[1, 0, 3, 4, 5, 6]) := mkSlice (w:=0) s40_B s66_B s66_L (by decide +kernel)
theorem s40_S1 : SliceN false s40_R s40_T (dup64 0x303030303030303,5,[0, 3, 5, 4, 6]) := mkSlice (w:=0) s40_B s51_B s51_L (by decide +kernel)
theorem s40_S2 : SliceN false s40_R s40_T (dup64 0x202020202020202,4,[3, 5, 4, 6]) := mkSlice (w:=1) s40_B s43_B s43_L (by decide +kernel)
theorem s40_S3 : SliceN false s40_R s40_T (dup64 0xffff0000ffff0000,10,[0, 1, 3, 6, 2, 5]) := mkSlice (w:=16) s40_B s75_B s75_L (by decide +kernel)
theorem s40_S4 : SliceN false s40_R s40_T (dup64 0xf0f0f0f,7,[1, 3, 0, 6, 4]) := mkSlice (w:=0) s40_B s69_B s69_L (by decide +kernel)
theorem s40_S5 : SliceN false s40_R s40_T (0xffffffffffffffff,9,[0, 1, 3, 2, 5, 4]) := mkSlice (w:=0) s40_B s76_B s76_L (by decide +kernel)
theorem s40_S6 : SliceN false s40_R s40_T (dup64 0x55005500550055,5,[1, 2, 6, 4, 5]) := mkSlice (w:=0) s40_B s51_B s51_L (by decide +kernel)
theorem s40_S7 : SliceN false s40_R s40_T (dup64 0x44004400440044,4,[2, 6, 4, 5]) := mkSlice (w:=2) s40_B s43_B s43_L (by decide +kernel)
theorem s40_S8 : SliceN false s40_R s40_T (dup64 0xf0f0f0f00000000,5,[0, 1, 3, 4, 6]) := mkSlice (w:=32) s40_B s70_B s70_L (by decide +kernel)
theorem s40_S9 : SliceN false s40_R s40_T (mk128 0xf0f0f0f0f0f0f0f 0,5,[1, 0, 3, 4, 5]) := mkSlice (w:=64) s40_B s70_B s70_L (by decide +kernel)
theorem s40_S10 : SliceN false s40_R s40_T (dup64 0xff00ff00ff00ff,8,[0, 1, 2, 4, 6, 5]) := mkSlice (w:=0) s40_B s66_B s66_L (by decide +kernel)
theorem s40_S11 : SliceN false s40_R s40_T (dup64 0xffffffff,9,[1, 0, 2, 3, 6, 4]) := mkSlice (w:=0) s40_B s76_B s76_L (by decide +kernel)
theorem s40_S12 : SliceN false s40_R s40_T (dup64 0xff00ff00000000,5,[0, 1, 2, 4, 6]) := mkSlice (w:=32) s40_B s70_B s70_L (by decide +kernel)
theorem s40_S13 : SliceN false s40_R s40_T (dup64 65535,7,[0, 1, 3, 2, 6]) := mkSlice (w:=0) s40_B s73_B s73_L (by decide +kernel)
theorem s40_S14 : SliceN false s40_R s40_T (0xffffffff00000000,5,[0, 1, 2, 3, 4]) := mkSlice (w:=32) s40_B s59_B s59_L (by decide +kernel)
theorem s40_S15 : SliceN false s40_R s40_T (0xf0f0f0f00000000,4,[0, 3, 1, 4]) := mkSlice (w:=32) s40_B s43_B s43_L (by decide +kernel)
theorem s40_S16 : SliceN false s40_R s40_T (0xff00ff00000000,4,[0, 2, 1, 4]) := mkSlice (w:=32) s40_B s43_B s43_L (by decide +kernel)
theorem s40_S17 : SliceN false s40_R s40_T (mk128 0xff00ff00ff00ff 0,5,[1, 0, 2, 4, 5]) := mkSlice (w:=64) s40_B s70_B s70_L (by decide +kernel)
theorem s40_S18 : SliceN false s40_R s40_T (0xffff0000ffff,7,[0, 1, 3, 2, 5]) := mkSlice (w:=0) s40_B s73_B s73_L (by decide +kernel)
theorem s40_S19 : SliceN false s40_R s40_T (dup64 0xf000f000f000f,5,[4, 0, 1, 6, 5]) := mkSlice (w:=0) s40_B s51_B s51_L (by decide +kernel)
theorem s40_S20 : SliceN false s40_R s40_T (dup64 0xffff0000ffff,8,[0, 1, 3, 2, 5, 6]) := mkSlice (w:=0) s40_B s72_B s72_L (by decide +kernel)
theorem s40_S21 : SliceN false s40_R s40_T (0xff00ff00ff00ff,7,[0, 2, 1, 5, 4]) := mkSlice (w:=0) s40_B s69_B s69_L (by decide +kernel)
theorem s40_S22 : SliceN false s40_R s40_T (dup64 0xffff0000,7,[1, 0, 2, 3, 6]) := mkSlice (w:=16) s40_B s67_B s67_L (by decide +kernel)
theorem s40_S23 : SliceN false s40_R s40_T (0xffffffff,5,[0, 1, 3, 2, 4]) := mkSlice (w:=0) s40_B s77_B s77_L (by decide +kernel)
theorem s40_S24 : SliceN false s40_R s40_T (0xcccccccccccccccc,5,[3, 0, 2, 5, 4]) := mkSlice (w:=2) s40_B s42_B s42_L (by decide +kernel)
theorem s40_S25 : SliceN false s40_R s40_T (0xcc00cc00cc00cc,4,[0, 2, 5, 4]) := mkSlice (w:=2) s40_B s43_B s43_L (by decide +kernel)
theorem s40_S26 : SliceN false s40_R s40_T (dup64 0xa0a0a0a,4,[1, 3, 6, 4]) := mkSlice (w:=1) s40_B s43_B s43_L (by decide +kernel)
theorem s40_S27 : SliceN false s40_R s40_T (dup64 0xf0f00000f0f0000,7,[1, 0, 5, 3, 6]) := mkSlice (w:=16) s40_B s67_B s67_L (by decide +kernel)
theorem s40_S28 : SliceN false s40_R s40_T (dup64 0xf0f0000,6,[1, 0, 3, 6]) := mkSlice (w:=16) s40_B s68_B s68_L (by decide +kernel)
theorem s40_S29 : SliceN false s40_R s40_T (dup64 0xf0000000f0000,4,[0, 1, 6, 5]) := mkSlice (w:=16) s40_B s43_B s43_L (by decide +kernel)
theorem s40_S30 : SliceN false s40_R s40_T (0xf0f00000f0f0000,4,[0, 1, 3, 5]) := mkSlice (w:=16) s40_B s43_B s43_L (by decide +kernel)
theorem s40_S31 : SliceN false s40_R s40_T (0xffff0000,4,[0, 1, 3, 2]) := mkSlice (w:=16) s40_B s43_B s43_L (by decide +kernel)
theorem s40_S32 : SliceN false s40_R s40_T (dup64 0xff000000ff0000,7,[0, 1, 6, 2, 5]) := mkSlice (w:=16) s40_B s67_B s67_L (by decide +kernel)
theorem s40_S33 : SliceN false s40_R s40_T (mk128 0xf0f0f0f 0,4,[1, 3, 0, 4]) := mkSlice (w:=64) s40_B s43_B s43_L (by decide +kernel)
theorem s40_S34 : SliceN false s40_R s40_T (0xff000000ff0000,6,[0, 1, 2, 5]) := mkSlice (w:=16) s40_B s68_B s68_L (by decide +kernel)
theorem s40_S35 : SliceN false s40_R s40_T (mk128 16711935 0,4,[1, 2, 0, 4]) := mkSlice (w:=64) s40_B s43_B s43_L (by decide +kernel)
theorem s40_S36 : SliceN false s40_R s40_T (0xffff0000ffff0000,7,[0, 1, 3, 2, 5]) := mkSlice (w:=16) s40_B s67_B s67_L (by decide +kernel)
theorem s40_S37 : SliceN false s40_R s40_T (dup64 16711680,4,[0, 1, 6, 2]) := mkSlice (w:=16) s40_B s43_B s43_L (by decide +kernel)
def s40_zAt : Nat → SliceD
  | 0 => (dup64 0xf0f0f0f0f0f0f0f,8,[1,0,3,4,5,6])
  | 1 => (dup64 0x303030303030303,5,[0,3,5,4,6])
  | 2 => (dup64 0x202020202020202,4,[3,5,4,6])
  | 3 => (dup64 0xffff0000ffff0000,10,[0,1,3,6,2,5])
  | 4 => (dup64 0xf0f0f0f,7,[1,3,0,6,4])
  | 5 => (0xffffffffffffffff,9,[0,1,3,2,5,4])
  | 6 => (dup64 0x55005500550055,5,[1,2,6,4,5])
  | 7 => (dup64 0x44004400440044,4,[2,6,4,5])
  | 8 => (dup64 0xf0f0f0f00000000,5,[0,1,3,4,6])
  | 9 => (mk128 0xf0f0f0f0f0f0f0f 0,5,[1,0,3,4,5])
  | 10 => (dup64 0xff00ff00ff00ff,8,[0,1,2,4,6,5])
  | 11 => (dup64 0xffffffff,9,[1,0,2,3,6,4])
  | 12 => (dup64 0xff00ff00000000,5,[0,1,2,4,6])
  | 13 => (dup64 65535,7,[0,1,3,2,6])
  | 14 => (0xffffffff00000000,5,[0,1,2,3,4])
  | 15 => (0xf0f0f0f00000000,4,[0,3,1,4])
  | 16 => (0xff00ff00000000,4,[0,2,1,4])
  | 17 => (mk128 0xff00ff00ff00ff 0,5,[1,0,2,4,5])
  | 18 => (0xffff0000ffff,7,[0,1,3,2,5])
  | 19 => (dup64 0xf000f000f000f,5,[4,0,1,6,5])
  | 20 => (dup64 0xffff0000ffff,8,[0,1,3,2,5,6])
  | 21 => (0xff00ff00ff00ff,7,[0,2,1,5,4])
  | 22 => (dup64 0xffff0000,7,[1,0,2,3,6])
  | 23 => (0xffffffff,5,[0,1,3,2,4])
  | 24 => (0xcccccccccccccccc,5,[3,0,2,5,4])
  | 25 => (0xcc00cc00cc00cc,4,[0,2,5,4])
  | 26 => (dup64 0xa0a0a0a,4,[1,3,6,4])
  | 27 => (dup64 0xf0f00000f0f0000,7,[1,0,5,3,6])
  | 28 => (dup64 0xf0f0000,6,[1,0,3,6])
  | 29 => (dup64 0xf0000000f0000,4,[0,1,6,5])
  | 30 => (0xf0f00000f0f0000,4,[0,1,3,5])
  | 31 => (0xffff0000,4,[0,1,3,2])
  | 32 => (dup64 0xff000000ff0000,7,[0,1,6,2,5])
  | 33 => (mk128 0xf0f0f0f 0,4,[1,3,0,4])
  | 34 => (0xff000000ff0000,6,[0,1,2,5])
  | 35 => (mk128 16711935 0,4,[1,2,0,4])
  | 36 => (0xffff0000ffff0000,7,[0,1,3,2,5])
  | 37 => (dup64 16711680,4,[0,1,6,2])
  | _ => (0,0,[])
theorem s40_Y : ∀ i < 38, SliceN false s40_R s40_T (s40_zAt i) := by
  intro i hi; interval_cases i
  · exact s40_S0
  · exact s40_S1
  · exact s40_S2
  · exact s40_S3
  · exact s40_S4
  · exact s40_S5
  · exact s40_S6
  · exact s40_S7
  · exact s40_S8
  · exact s40_S9
  · exact s40_S10
  · exact s40_S11
  · exact s40_S12
  · exact s40_S13
  · exact s40_S14
  · exact s40_S15
  · exact s40_S16
  · exact s40_S17
  · exact s40_S18
  · exact s40_S19
  · exact s40_S20
  · exact s40_S21
  · exact s40_S22
  · exact s40_S23
  · exact s40_S24
  · exact s40_S25
  · exact s40_S26
  · exact s40_S27
  · exact s40_S28
  · exact s40_S29
  · exact s40_S30
  · exact s40_S31
  · exact s40_S32
  · exact s40_S33
  · exact s40_S34
  · exact s40_S35
  · exact s40_S36
  · exact s40_S37
noncomputable def s40_cT : BTree (Nat × List (Nat × Nat × Nat)) := TN (TN (TN (TN (TN (
  TL [(0,[]),(1,[]),(2,[]),(3,[(1,1,4),(0,6,0)]),(3,[(0,0,1),(1,6,4)]),(4,[(0,0,2)]),(5,[(0,0,1),(1,6,3)]),(3,[(1,0,4),(0,6,1)])]) (
  TL [(11,[(1,1,4)]),(3,[(1,1,5),(1,0,3),(1,3,5)]),(3,[(1,1,5),(1,0,3),(0,6,7)]),(5,[(0,0,1),(1,6,4)]),(11,[(1,1,4),(0,6,0)]),(18,[(1,2,3)]),(13,[(1,2,3)]),(13,[(1,2,3),(0,5,4)])])) (
  TL [(18,[(1,0,1)]),(18,[]),(5,[(1,0,1),(0,6,4)]),(11,[(1,0,1),(0,6,4)]),(31,[]),(3,[(1,0,1),(0,6,5),(0,6,3)]),(3,[(1,0,1),(0,5,6)]),(11,[])])) (TN (
  TL [(21,[]),(3,[(0,0,1),(1,2,4)]),(22,[]),(23,[]),(3,[(0,0,1),(1,3,5)]),(3,[(1,0,1),(1,6,4)]),(20,[(1,1,3)]),(4,[])]) (
  TL [(11,[(0,1,3)]),(34,[(0,0,1)]),(3,[(1,0,2),(0,1,6),(1,7,3)]),(35,[]),(27,[(0,0,1),(1,5,4)]),(3,[(1,1,4),(0,0,6),(1,7,3)]),(3,[(1,2,4),(1,1,4),(0,7,0)]),(3,[(1,1,4),(1,0,2),(1,2,4)])]))) (TN (TN (TN (
  TL [(3,[(0,0,1),(1,3,6)]),(11,[(0,0,1),(1,6,4)]),(3,[(0,1,0),(1,6,3),(1,6,5)]),(12,[]),(13,[(0,0,1)]),(14,[]),(3,[(0,0,1),(1,6,5)]),(15,[])]) (
  TL [(5,[(1,3,4)]),(37,[]),(13,[(0,0,2)]),(21,[(0,0,3)]),(3,[(1,2,5),(0,6,0)]),(3,[(1,2,5)]),(11,[(0,1,4)]),(5,[(0,0,4)])])) (
  TL [(33,[]),(5,[(0,0,3)]),(21,[(0,0,1)]),(3,[(1,0,4)]),(5,[(1,0,3)]),(3,[(0,0,1),(1,6,2)]),(32,[(0,0,1)]),(3,[(1,1,2),(0,6,0)])])) (TN (
  TL [(5,[(1,0,1)]),(13,[(1,0,1)]),(27,[(1,1,4)]),(13,[]),(5,[(1,1,4)]),(3,[(1,0,1),(1,1,5)]),(28,[]),(3,[(1,0,1),(1,1,5),(1,2,5)])]) (
  TL [(34,[(1,1,2)]),(3,[]),(5,[(1,0,4)]),(3,[(1,0,5),(1,0,3)]),(36,[]),(3,[(1,0,3),(1,1,3)]),(11,[(1,0,4),(0,6,1)]),(3,[(1,1,3),(0,6,0)])])))) (TN (TN (TN (TN (
  TL [(6,[]),(7,[]),(3,[(1,2,4),(0,0,1),(1,7,2)]),(8,[]),(9,[]),(10,[]),(3,[(0,0,1)]),(11,[(0,0,1)])]) (
  TL [(3,[(1,1,5)]),(3,[(1,0,3),(1,3,4)]),(34,[(1,1,3)]),(11,[(1,3,4)]),(3,[(1,0,3),(1,3,5)]),(13,[(1,1,4)]),(3,[(1,2,4)]),(34,[])])) (
  TL [(5,[]),(3,[(1,0,1),(1,2,4)]),(3,[(1,0,1),(1,2,5)]),(3,[(1,0,1),(1,3,5)]),(5,[(0,0,3),(1,6,1)]),(5,[(0,0,3),(1,6,2)]),(32,[]),(11,[(0,0,3),(1,6,4)])])) (TN (
  TL [(24,[]),(5,[(1,1,3)]),(25,[]),(26,[]),(3,[(1,1,4),(1,0,1)]),(3,[(1,0,1),(1,1,4),(1,2,4)]),(3,[(1,0,1)]),(11,[(1,0,1)])]) (
  TL [(3,[(1,1,4)]),(18,[(1,0,2)]),(3,[(1,1,4),(1,0,3),(0,6,7)]),(3,[(1,1,4),(1,0,3)]),(13,[(1,1,3)]),(3,[(1,1,4),(1,2,4)]),(3,[(1,2,4),(1,1,6)]),(3,[(1,0,2),(1,2,4)])]))) (TN (TN (TN (
  TL [(16,[]),(5,[(0,0,1)]),(17,[]),(18,[(0,0,1)]),(3,[(1,2,4),(0,0,1),(1,7,3)]),(13,[(0,0,1),(1,5,4)]),(19,[]),(20,[(1,2,3)])]) (
  TL [(4,[(0,2,3)]),(13,[(0,0,4)]),(3,[(1,3,5),(0,6,0)]),(3,[(1,3,5)])])) (
  TL [(11,[(1,0,3),(0,6,1)]),(21,[(0,0,2)]),(32,[(1,1,3)]),(5,[(0,1,3),(1,6,0)]),(32,[(1,1,4)]),(11,[(0,1,3),(1,6,0)]),(3,[(1,2,4),(0,6,0)]),(4,[(0,1,2)])])) (TN (
  TL [(3,[(1,0,1),(1,1,5),(1,3,5)]),(27,[(1,0,1)]),(3,[(1,0,1),(0,4,6)]),(29,[]),(3,[(1,0,1),(0,6,4),(0,6,2)]),(5,[(1,0,1),(0,6,3)]),(30,[]),(3,[(1,0,1),(0,6,4),(0,6,3)])]) (
  TL [(3,[(1,0,5)]),(22,[(0,0,1)]),(22,[(0,0,1),(1,5,4)]),(3,[(1,1,5),(0,0,6),(1,7,3)]),(5,[(1,1,4),(0,6,0)]),(3,[(1,1,5),(0,6,0)]),(3,[(1,3,5),(1,1,5),(0,7,0)]),(3,[(1,1,5),(1,0,3)])]))))
noncomputable def s40_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s40_cT.get (0,[]) i
noncomputable def s40_cutAt (i : Nat) : CutV := mkCutF false s40_zAt (s40_cAt i)
noncomputable def s40_kwT : BTree KwD := TN (TN (TN (TN (TN (
  TL [(5,50,4,49,1,38),(38,9,34,5,6,41),(41,6,9,38,40,5),(41,6,40,5,33,10),(41,6,33,10,9,38),(38,9,36,10,6,41),(5,50,4,49,33,38),(19,12,22,5,25,10)]) (
  TL [(10,81,8,19,66,73),(41,50,97,38,40,19),(49,6,17,38,52,5),(38,9,36,10,35,5),(38,9,35,5,6,41),(70,9,67,5,6,73),(70,9,6,73,68,10),(41,6,9,38,104,5)])) (TN (
  TL [(82,9,88,10,18,73),(19,72,18,73,81,10),(10,81,72,19,2,73),(41,6,44,5,9,38),(41,6,40,5,9,38),(38,9,44,10,34,5),(38,9,44,10,6,41),(5,50,6,19,17,38)]) (
  TL [(82,9,68,10,66,5),(82,9,66,5,6,73),(19,12,6,5,9,10),(38,9,36,10,50,5),(38,9,36,10,6,73),(38,81,36,19,98,5),(19,36,18,5,81,38),(38,9,6,73,36,10)]))) (TN (TN (
  TL [(41,6,44,5,33,10),(41,6,9,38,44,5),(49,6,17,38,48,5),(38,9,6,41,36,10),(5,50,36,49,1,38),(73,50,9,82,104,49),(5,50,4,49,3,38),(70,50,3,38,6,82)]) (
  TL [(73,50,65,10,9,82),(73,6,33,10,9,38),(10,81,8,19,3,5),(38,81,98,5,6,49),(19,12,50,5,17,10),(41,50,33,10,36,19),(19,12,18,5,81,10),(38,81,36,19,6,49)])) (TN (
  TL [(5,50,6,19,3,38),(19,52,18,49,17,38),(10,81,8,19,3,73),(41,81,33,73,9,49),(38,81,34,73,6,49),(38,9,6,41,36,5),(5,36,6,41,9,38),(5,40,6,41,9,10)]) (
  TL [(5,50,1,38,12,19),(70,17,68,19,66,5),(70,9,36,10,6,41),(41,6,9,70,40,5),(38,81,12,19,34,5),(49,6,81,38,50,5)])))) (TN (TN (TN (
  TL [(70,9,3,5,6,73),(10,81,8,82,2,73),(5,50,36,19,1,38),(73,50,9,82,104,19),(5,50,4,19,1,38),(5,50,4,19,33,38),(70,50,98,38,6,82),(19,12,50,5,25,10)]) (
  TL [(5,50,9,38,4,19),(73,6,104,5,9,70),(73,6,9,70,104,5),(19,36,18,5,25,38),(5,50,12,49,3,38),(41,50,40,49,3,10),(5,50,36,19,3,38),(73,50,9,82,72,19)])) (TN (
  TL [(38,17,36,19,34,5),(19,12,18,5,25,10),(19,12,6,5,17,10),(5,50,4,19,17,38),(38,17,36,19,50,5),(19,12,18,5,9,10),(70,9,68,10,66,5),(70,9,76,10,66,5)]) (
  TL [(5,50,65,10,4,19),(10,81,8,19,34,73),(5,50,4,19,3,10),(70,50,66,10,6,82),(73,6,9,70,68,5),(49,6,81,10,48,5),(5,50,4,19,9,38),(41,6,40,5,97,10)]))) (TN (TN (
  TL [(82,9,18,73,81,5),(10,81,2,73,9,19),(82,9,81,10,18,73),(73,6,9,70,65,10),(5,50,1,38,6,19),(49,6,50,5,17,38),(38,9,6,41,34,5),(49,6,48,5,17,38)]) (
  TL [(73,50,72,19,9,82),(82,9,80,10,50,73),(73,6,72,5,65,10),(73,6,72,5,3,10),(49,6,88,5,81,38),(49,6,81,38,25,70),(41,6,9,70,72,5),(41,6,104,5,33,10)])) (
  TL [(19,36,22,5,17,38),(19,36,50,5,17,38),(5,50,1,38,36,19),(19,36,18,41,17,38),(10,81,68,19,66,73),(41,50,33,38,36,19),(41,6,9,38,36,5),(5,50,33,38,4,19)])))) (TN (TN (TN (TN (
  TL [(5,50,4,19,3,38),(70,50,67,38,6,82),(73,6,9,70,72,5),(19,12,22,5,81,10),(10,81,8,19,2,73),(41,6,33,10,40,5),(70,9,66,5,6,73),(38,9,3,5,6,41)]) (
  TL [(73,6,9,70,76,5),(19,68,22,5,81,70),(41,6,9,38,33,10),(70,9,68,10,6,73),(19,68,22,5,17,70),(19,44,18,41,17,10),(41,22,9,38,44,19),(5,50,3,38,4,19)])) (TN (
  TL [(38,17,50,5,6,49),(49,6,9,38,50,5),(19,36,18,5,17,38),(19,68,18,5,17,70),(38,9,100,10,34,5),(41,18,33,10,40,19),(19,12,22,5,17,10),(41,6,33,10,44,5)]) (
  TL [(49,6,48,5,81,38),(5,50,9,38,36,19),(5,50,9,38,68,19),(19,84,18,5,17,82),(19,68,18,5,81,10),(10,81,8,19,66,5),(10,81,12,19,66,5),(10,81,8,19,34,5)]))) (TN (TN (
  TL [(70,50,35,38,6,82),(73,6,65,10,9,70),(70,50,66,38,6,82),(19,12,18,5,17,10),(10,81,9,19,2,73),(82,9,18,73,81,10),(5,50,6,19,1,38),(5,81,9,19,3,73)]) (
  TL [(19,40,50,41,25,10),(38,81,100,19,6,49),(38,81,6,49,100,19),(19,100,50,5,81,38),(41,50,40,19,33,10),(73,50,104,19,9,82),(41,50,33,10,40,19),(5,50,12,19,1,38)])) (
  TL [(5,50,12,19,9,38),(41,22,40,19,9,38),(5,50,12,49,9,38),(49,22,17,38,48,19),(19,44,18,5,17,38),(38,25,36,19,34,5),(5,50,9,38,12,19),(41,22,9,38,40,19)]))) (TN (TN (TN (
  TL [(38,9,36,10,34,5),(5,50,1,38,4,19),(19,12,50,5,81,10),(5,50,6,49,1,38),(49,6,17,38,50,5),(41,50,40,49,33,10),(73,6,3,10,9,70),(73,50,9,82,72,49)]) (
  TL [(10,81,68,19,3,73),(38,81,6,49,36,19),(5,50,68,49,3,38),(5,50,3,38,9,82),(5,50,9,82,68,49),(73,50,9,82,68,49),(38,9,34,5,6,73),(41,50,40,19,3,10)])) (TN (
  TL [(41,6,104,5,9,38),(38,9,100,10,6,41),(5,50,6,49,3,38),(19,44,18,41,17,38),(38,17,36,19,6,49),(5,50,3,38,6,19),(19,68,18,5,81,70),(38,81,100,19,34,5)]) (
  TL [(10,81,8,19,6,73),(41,6,97,10,9,38),(82,9,52,10,50,5),(5,50,9,82,4,19),(41,6,97,10,40,5),(70,9,76,10,6,73),(41,50,33,10,12,19),(49,6,25,38,50,5)]))) (TN (TN (
  TL [(82,9,18,73,80,10),(19,40,18,41,17,10),(73,6,72,5,9,70),(19,72,18,73,17,10),(41,6,33,10,104,5),(19,88,18,73,17,82),(82,25,80,19,18,73),(19,40,18,41,25,10)]) (
  TL [(38,9,36,10,3,5),(38,9,12,10,34,5),(73,6,9,38,40,5),(10,81,8,19,6,49),(41,50,36,19,33,10),(73,50,97,10,9,82),(10,81,40,19,6,73),(73,6,65,10,72,5)])) (
  TL [(70,25,68,19,6,73),(5,50,68,19,65,38),(38,81,36,19,34,5),(38,81,34,5,6,49),(5,50,68,49,65,38),(5,50,65,38,68,19),(38,81,36,19,34,73),(73,18,9,82,72,19)]))))
noncomputable def s40_kwAt (i : Nat) : KwD := s40_kwT.get (0,0,0,0,0,0) i
noncomputable def s40_kcT : BTree (List Nat) := TN (TN (TN (TN (TN (
  TL [[0,1,2],[3,4,2],[7,5,2],[8,9,10],[11,12,13],[0,14,10],[0,15,2],[0,16,10]]) (
  TL [[78,32,67,12,5,4],[78,139,136],[78,98,13],[140,12,60],[141,5,142],[8,42,136],[81,24,143],[43,139,136]])) (TN (
  TL [[43,5,2],[54,52,53],[43,86,25],[75,86,25],[43,87,52],[75,86,52],[74,46,68,24,5,1],[75,46,88,76,89,1]]) (
  TL [[198,20,200,122,167,123],[96,1,34],[74,24,201],[97,24,202],[97,92,107],[78,5,2],[81,70,2],[203,62,10]]))) (TN (TN (
  TL [[51,49,50],[52,53,54],[1,28,46],[46,1,34],[52,55,54],[44,41,56],[57,12,13],[57,3,58,12,50,41]]) (
  TL [[24,14,134],[168,69,114],[95,1,170],[171,95,114],[113,139,19],[113,172,173,12,139,41],[113,12,174],[164,175,176,24,139,14]])) (TN (
  TL [[59,62,10],[115,116,117],[8,100,118],[74,116,119],[74,120,10],[57,121,105,122,5,123],[124,42,31],[97,122,125]]) (
  TL [[20,1,223],[43,5,33],[164,24,224],[75,225,25],[75,20,58,225,120,14],[94,95,25],[43,226,227],[43,228,119]])))) (TN (TN (TN (
  TL [[0,1,34],[24,1,35],[36,16,37],[38,39,10],[6,40,10],[29,41,31],[36,14,37],[38,42,10]]) (
  TL [[150,42,151],[152,99,153],[154,155,156],[148,42,157],[148,42,31],[150,42,19],[122,123,153],[159,160,151]])) (TN (
  TL [[98,99,35],[12,4,35],[47,100,101],[102,47,93],[103,47,93],[57,5,2],[43,104,105,24,5,1],[106,14,31]]) (
  TL [[43,209,165],[210,211,10],[75,120,212],[43,187,213],[43,139,10],[43,214,68,24,5,1],[43,215,68,216,5,217],[43,218,219]]))) (TN (TN (
  TL [[43,46,68,69,70,1],[71,72,28],[46,1,73],[74,24,25],[74,20,53,24,5,1],[43,69,52],[53,54,52],[74,24,52]]) (
  TL [[185,14,134],[46,14,146],[183,161,186],[188,189,10],[74,190,191],[192,193,134],[194,195,144],[197,163,35]])) (
  TL [[57,128,129],[57,5,111],[78,5,130],[131,132,35],[131,133,134],[7,5,33],[0,1,135],[78,44,79]])))) (TN (TN (TN (TN (
  TL [[18,14,19],[20,14,10],[21,22,10],[23,24,25],[26,24,25],[27,1,28],[29,30,31],[32,4,33]]) (
  TL [[43,24,144],[43,20,145,24,139,14],[113,24,114],[20,14,146],[147,24,25],[43,139,146],[148,14,31],[149,41,31]])) (TN (
  TL [[43,24,52],[90,42,10],[91,92,2],[63,70,2],[81,69,93],[94,95,93],[96,42,10],[97,5,34]]) (
  TL [[81,5,2],[94,169,2],[204,169,2],[43,128,119],[57,205,129],[166,206,143],[43,205,119],[43,207,208]]))) (TN (TN (
  TL [[57,44,13],[59,44,60],[27,1,2],[61,62,10],[63,64,10],[65,66,13],[46,1,2],[43,20,67,24,5,1]]) (
  TL [[113,172,176,12,177,160],[178,41,10],[32,41,10],[179,30,10],[24,123,153],[180,181,182],[183,30,10],[184,14,134]])) (TN (
  TL [[122,123,35],[91,122,125],[63,70,111],[57,122,125],[94,95,125],[98,100,35],[115,126,117],[61,62,127]]) (
  TL [[43,172,176,209,177,160],[20,123,229],[43,12,79],[43,185,25]])))) (TN (TN (TN (
  TL [[43,24,25],[6,22,10],[44,41,45],[46,1,28],[8,42,10],[47,42,48],[49,50,51],[45,44,41]]) (
  TL [[98,22,134],[162,163,35],[164,98,165],[81,8,68,24,5,1],[17,41,134],[166,122,143],[166,8,68,122,167,123],[8,100,2]])) (TN (
  TL [[97,5,107],[108,109,110],[81,69,110],[65,66,77],[43,24,110],[91,92,111],[112,92,33],[113,80,114]]) (
  TL [[43,122,119],[43,216,220],[81,221,10],[94,66,13],[43,209,174],[43,196,186],[43,209,222],[43,21,200,122,167,123]]))) (TN (TN (
  TL [[75,76,52],[57,12,77],[78,12,79],[43,12,13],[74,80,25],[81,69,25],[82,83,68,84,5,72],[85,20,68,24,5,1]]) (
  TL [[81,20,68,24,5,1],[20,158,186],[172,160,151],[198,122,25],[81,24,25],[3,41,10],[20,1,2],[12,161,199]])) (
  TL [[7,70,33],[32,41,136],[137,66,79],[78,5,33],[78,98,79],[78,3,68,98,5,4],[78,67,32,5,12,138],[78,20,68,24,5,1]]))))
noncomputable def s40_kcAt (i : Nat) : List Nat := s40_kcT.get [] i
def s40_permAt : Nat → List Nat
  | 0 => []
  | 1 => [0,2,5]
  | _ => []
noncomputable def s40_t : FTabs := ⟨156, s40_cutAt, [(5,32),(10,1024),(19,524288),(38,0x4000000000),(70,mk128 64 0),(41,0x20000000000),(73,mk128 512 0),(49,0x2000000000000),(82,mk128 262144 0)], 230, s40_kwAt, 236, s40_kcAt, 2, s40_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s40_W : FTabsP false s40_R s40_T s40_t :=
  ⟨cutsGoodF s40_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s40_T (s40_kwAt j)) 230 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s40_kcAt j).all (fun e => Nat.blt e 230)) 236 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s40_T (s40_permAt j)) 2 0 = true) i (Nat.zero_le i) hi⟩
def s40_st6 (_ : Nat) : List Nat := []
theorem s40_I6 : LevelNF false s40_T 6 0 s40_st6 := by intro j hj; omega
noncomputable def s40_stT7 : BTree (Nat × Nat) := 
  TL [(0xf00500400300b,262207),(0x5004003002001,0x2d041008),(0x8005042002001,0x4404300f),(0x45004003002001,0x3f008005),(0x47004046002001,184328)]
noncomputable def s40_st7 (i : Nat) : List Nat := getW swAt (s40_stT7.get (0,0) i)
noncomputable def s40_hT7 : BTree (List Nat) := 
  TL [[0x2b02c029],[0x9002015,4422170],[0x2100a00c086],[0x88007009],[0xd01b003]]
noncomputable def s40_h7 (i : Nat) : List Nat := s40_hT7.get [] i
noncomputable def s40_chk7 (j : Nat) : Bool := stOKF false s40_T s40_t 6 0 s40_st6 (s40_st7 j) (s40_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s40_C7 : sp s40_chk7 5 0 := span_ok (by decide +kernel)
theorem s40_I7 : LevelNF false s40_T 7 5 s40_st7 := levelStepF s40_B s40_W s40_I6 s40_C7
noncomputable def s40_stT8 : BTree (Nat × Nat) := TN (TN (TN (
  TL [(0x42007003002001,0x2d008005),(0x5004003002001,294921),(0x5004003002001,0x40048008),(0x42004003002001,0x48008005),(0x5004003002001,0x49048008),(0x17004012002001,0x2d008005),(0x1700402800300b,0x2d008005),(0x500402800300b,0x3f02d008)]) (
  TL [(0x4028003002001,0x4003f008005),(0x5004003002001,0x40058008),(0x5004003002001,368648),(0x400300200105b,0x4002d005),(0x5004003002001,0x4303f00f008),(0x4a004003002001,0x3f02d00f008),(0x5004003002001,0x4003f00f),(0x5004003002001,0x2d05c008)])) (TN (
  TL [(0x404d012002001,32773),(0x304d04e002001,20484),(0x400304f002001,0x2d008005),(0x4003050002001,0x2d008005),(0x5042004051001,184328),(0x5042003002001,335880),(0x4028003053001,0x2d008005),(0x5004003053001,0x2d00f008)]) (
  TL [(0x5e004003002001,184328),(0x5004046002001,0x3f02d008),(0x8005042002001,278595),(0x5042003002001,0x40044008),(0x45004003002001,0x2d008005),(0x5004003002001,0x2d05f008)]))) (TN (TN (
  TL [(0x4200402800b001,0x2d008005),(0x5004012002001,0x3f02d008),(0x400300b002001,0x2d00804a),(0x800500400300b,0x3f02d00f),(0x500400300b001,0x2d04b00f),(0x4a00400300b001,0x2d00f008),(0x500400300b001,0x4002d00f),(0x504c012002001,184328)]) (
  TL [(0x5042003002001,0x3f02d04b008),(0x5042003002001,0x4402d00f008),(0x42004003002001,0x2d00804a),(0x42004003002001,0x4003f008005),(0x5004003002001,0x4404300f008),(0x5004003002001,0x4004300f),(0x4a004003002001,0x4002d00f),(0x4a004003002001,0x5d02d008)])) (
  TL [(0x4003054002001,0x2d008005),(0x5004003002001,348168),(0x5004003002001,352264),(0x42004002001057,0x2d008005),(0x42017028002001,0x2d008005),(0x42017003002001,0x2d00f008005),(0x5004003002001,0x5802d00f008),(0x4059003002001,0x2d008005)]))
noncomputable def s40_st8 (i : Nat) : List Nat := getW swAt (s40_stT8.get (0,0) i)
noncomputable def s40_hT8 : BTree (List Nat) := TN (TN (TN (
  TL [[0x100200a00300b009,0xd00c001,0xfa674403eb9d0],[0x1300a003009002,0xfa853403e994b,0xfa254003e994e,0xfa205003e8951],[0x101b00200901200d,0x101c01500a01a003,6,4098442],[0x100200a00300901d,0x1201c01b00d,0xfb675003eb9d0,0xfa236003e91d7],[0x101b00200901200d,0x1c01e00a003,0xfa222c03e898a,20482328],[0x600100200a003],[40963,20541960],[0x2c00a02902b003]]) (
  TL [[0x606d00a02c,0xfdc4600439217],[0x100a01b00902c00d,24597,0xfa222c043798a],[0x107b00a01200d009,507934,0xfd212803ee941,0x4f7c64003ed94b,20838611],[0x102401007f015003,125,0xfa470c03f11c2,0xfc461803f1185,0xfc465003f118b,0xfd266003f4997],[0x600a00304202c,4221217],[0xa00c015029,0xfd20880437a1f],[0x104201c02902c082,0x1001a034015,0xfc42103a98a00,0x10e463c03e888b,0xfa464c03ed990,0x10de3580437994,0x101a26404378d7,0x4f8646403f48d9],[0x100208300a006003,0x108400c015009001,0x1200707d085,0x101a64403ed990,0xfa465003f4993,0xfd276403f4817,0xfd206c13e1a1a]])) (TN (
  TL [[0x103f03e01800a003,0x2c02b040,0xfa6530139b9c6],[0x102404404300a003,0x2b02c046045,4112722],[0x100200900a00301f,0x100600401500e001,0xd00700c,0xfda75403f39d4,0xfda76003ff1d7],[0x102c003045009024,0x101500102900a002,0x7006004,0xfa273803eb9cd,0xfb065403eb994,0xfa266003e8997],[0x103300a028006009,0x2b03701f,0xfa650813b1981,0x4ec821803eb145,0x4eca73813af887,4102481],[0x102104f01f003002,0x5100d03c,0x4ee661813b9081,0xfb652403e9947,0xfa654013ba1cd],[0x5b00100300a],[0x1405e05d00600a]]) (
  TL [[0x3701804201500c,0xfaa50003e9840,0xfac0081390181,0xfa601c03ea803,0xfa603c13e31cb,20855183],[0x101400100201b003,0x600d033,61458712],[0x100d062086051021,144,0xfda50003e9840,0x108450c03eb001,0x4fba21003eb004,0xfa601813d5185,0xfa60243a9a948,0xfa653013ef189,0x4fc064c13ef992],[0x109001402105100d,31,0xfb261c03ec086,0x4fb883c044598a,0xfa664c13efa11],[0x100600100902401f,0x100e00a002003007,16405,0xea7062c3a9b986],[0x1007001009064018,0x103f00a002003006,0xe00c004015]]))) (TN (TN (
  TL [[0x2e00102b00300a,0xfb47501397202],[0x100100200a033003,24589,20484376],[0x103700c01502900a,114710,0xfaa64c139110e],[0xa00302b02c029,61442583],[0x3801002b00300a,4190605],[0x3201502900a,4182414],[0x101002c00302b029,57,0xffa6403a98a05],[0x102c03d03c00a003,0x2b01f029,0x4e6c718139a9c2,0xfb454003ea94e,4153684]]) (
  TL [[0x87064003006,0x111887c3a9b211],[0x100d00c086006019,33,0x111687c3a9aa13],[0x101402003700a086,0x1601500c,0xfa660c03eb182,0xfa602403e9888,0xfa664c13e320f,0x4f8e85803e9816],[0x608707501b00d,0x111885c044aa12,0xea6e47403e921b],[0x602100a00c042,61450767],[0x103700200301800c,0x1001a01504201c,0xfc421003fe980,0x10da73403ed985,4118932],[0x101c01602901400c,21,0x10de61403f4804],[49162,61460757]])) (
  TL [[0x100200a00901f001,0x100600401500e003,0xd00700c],[0x106200a003009002,0x6400d051063,0x4f4462c03e994b],[0x106500a003009002,0x6400d051066,0x4f4672c03eb14b],[0x100301b014001009,421890,0x4f4681813d0a05,0xfac75403ed1d4],[0x6800100a002003,0x4f484341397200],[0x300600a02c,0xfac47c03ed918],[0xa01506a02b003,0xea664880437a1f],[0x100c004001003002,0xa06b06600d,0xfa474803eb1ce,0xfdc66c13d4214]]))
noncomputable def s40_h8 (i : Nat) : List Nat := s40_hT8.get [] i
noncomputable def s40_chk8 (j : Nat) : Bool := stOKF false s40_T s40_t 7 5 s40_st7 (s40_st8 j) (s40_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s40_C8_0 : sp s40_chk8 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s40_C8_1 : sp s40_chk8 8 8 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s40_C8_2 : sp s40_chk8 8 16 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s40_C8_3 : sp s40_chk8 8 24 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s40_C8_4 : sp s40_chk8 8 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s40_C8_5 : sp s40_chk8 8 40 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s40_C8_6 : sp s40_chk8 6 48 := span_ok (by decide +kernel)
theorem s40_C8 : sp s40_chk8 54 0 := (range_split s40_C8_0 (range_split s40_C8_1 (range_split s40_C8_2 (range_split s40_C8_3 (range_split s40_C8_4 (range_split s40_C8_5 s40_C8_6))))))
theorem s40_I8 : LevelNF false s40_T 8 54 s40_st8 := levelStepF s40_B s40_W s40_I7 s40_C8
noncomputable def s40_stT9 : BTree (Nat × Nat) := TN (TN (TN (TN (
  TL [(0x4060003002001,0x2d008005),(0x400300200101e,0x48008005),(0x5004003002001,0x2d009008),(0x5004003002001,294920),(0x400300200101e,0x2d008005042),(0x400300200101e,0x4002d008005),(0x2800300b002001,0x2d008005004),(0x402800300b001,0x2d008005)]) (
  TL [(0x400300200106f,0x2d008005)])) (
  TL [(0x4028003002001,0x2d008005017),(0x4028003002001,0x3f02d008005),(0x4028003002001,0x2d008005042),(0x42017003002001,0x2d008005),(0x5004003002001,0x2d068008),(0x4028003002001,0x4402d008005),(0x4028003002001,0x4002d008005),(0x5004003002001,0x3f02d022008)])) (TN (
  TL [(0x400300b002001,0x2d04b008005),(0x400300b002001,0x4002d008005),(0x4003051002001,0x2d008005),(0x5004003051001,184328),(0x5061003002001,184328),(0x5004003002001,335880),(0x5004003002001,401416),(0x42004002001063,0x2d008005)]) (
  TL [(0x4a004003002001,0x2d00f008),(0x4a004003002001,184328),(0x5004003002001,0x4003f008),(0x5004003002001,0x5d02d00f008),(0x406b003002001,0x2d008005),(0x5004003002001,442376),(0x400300200106d,0x2d008005),(0x5042003002001,0x4402d008)]))) (TN (TN (
  TL [(0x400300b002001,0x2d00f008005),(0x500400300b001,0x2d00f008),(0x400b012002001,0x2d008005),(0x5004012002001,184328),(0x300b013002001,0x2d008004),(0x4003013002001,184328),(0x300b04e002001,0x2d005004),(0x400300b002001,0x2d008005042)]) (
  TL [(0x5004003002001,0x6903f008),(0x400300200106a,0x2d008005),(0x400300200105b,0x2d008005),(0x5004003002001,0x3f02d00f008),(0x42004003002001,0x2d00f008005),(0x5004003002001,0x4302d00f008),(0x5004003002001,0x4303f008),(0x5004003002001,0x4402d00f008)])) (TN (
  TL [(0x4003002001064,0x2d008005),(0x4003065002001,0x2d008005),(0x4066003002001,0x2d008005),(0x3002067001039,0x2d008005004),(0x28003002001039,0x2d008005004),(0x4003002001039,0x2d00f008005),(0x4003002001039,0x2d010008005),(0x4003002001057,0x2d008005)]) (
  TL [(0x5042003002001,0x2d04b008),(0x42004003002001,0x4002d008005),(0x5004003002001,0x44043008),(0x5004003002001,0x4402d010008),(0x5004003002001,0x40044008),(0x400300200106e,0x2d008005),(0x5004003002001,0x4302d04b008),(0x5004003002001,0x40043008)])))
noncomputable def s40_st9 (i : Nat) : List Nat := getW swAt (s40_stT9.get (0,0) i)
noncomputable def s40_hT9 : BTree (List Nat) := TN (TN (TN (TN (
  TL [[0x1007006003005002,0xe008004001,0xfa652403eb003,0xfa653003ea14b,0xea6473803e994e,0xfa654803e9951,0xfa855013899d2,0xfa6554138a1d4,0xfb655c138a9d5,0xfa856c03e9958],[0x100a003011009002,18,0x4e2470813888c2,0xfa25141388803,0x4e30714138b985,0xfa65483a99a05,0xfa655403ea154,0xfa256003e8957,4098395],[0x1015014013010006,0x100e01800c017016,0x7004019,0xfc450403ed140,0x4e3261003ed142,0xfa851c03f1146,0x4e3462803e8948,0xfb653403e894c,0x4e28640138d98f,0x4e38650138d193,0x4e3a76c3a9b1da],[73745,0x4e3e104138f140,0x4e421081390141,0x4e465101391142,0x4e445141388845,0x4e485181389046,0x4e305241388807,0x4e2212c138880a,0x4e4a5343a9b94b,0x4e24538138884e,0x4e22044138c150,61458772],[0x1003009006022002,0x102001f00e00100a,0x701502100b,0xea6480803e9802,0xea6280c03e9803,0xfa60101394904,0xfa66181389a04,0xea7081803ed9c6,0xea6e81c03e9807,0xfa676403eb9d8,0xfa677403ed9dc,0xfa678003e91df],[0x1009010006002015,0x1024007023014025,0x500a01a003,0xfa270c03ea1c2,0xea6c81403e8805,0xea6a81803e8806,0xfa201c1394907,0xfc4634138ea07,0xfa865c03e8992,0xfa866403ea198,0xfa267003e899b,4098461],[0x102702600100a003,0x2a029028006,0x4e5a4483a9e111],[0x102902c02d00a003,176129,0xea7e7183a9e9c3,0x4e562201395887,0x4e562281397889,0x4e60230139588b,0xea8273803f694e,0x4e5e75003ea951,0xffa56c03ed157]]) (
  TL [[0x109704500a024009,0x100e00109b099098,0x701a006004015,0x4ff470413948c1,0x4ff670803ec142,0xfb052013949c3,0x13413c13de98c,0x4ff865c03ec152,0x4e52660004a158]])) (
  TL [[0x600100200a003,0xead28403a9ea00,0x4e5285813d2916],[0x103300100a002003,0x602706c00d,0xead87403a9fa00,0xeadc75c03e91d5,0xeade46413d3a18,0x4e244801394a19,61573537],[0x100300a028002001,0x102e03700606f00e,0x2702100b02006e,0xfe460403f6980,0xfa675003eb002,0xfa677403e99d9,0xfa678000148e0],[0x104f07002102c003,1,0x4efc2043aa11c0,0xead261c03eb003,0xfac5243ab4088,0x10685303ab594b,0x4f5274013bf0cd,0x4f5474403eb151,0x4e4424803eb012,0x4ec275413d59d4,0xfac56003eb157,4299099],[0x100c03702800600a,0x103401900e018016,7,0x4f4c6101397980,0x4e5261413d6885,0x4e5a7343ab7146,0x4f2e6501396993,0xeae876813968d7,20804059],[0x100d01900202b00a,0x101c00e001071003,0x4027021007051,0xfa604003eb002,0xfa664c13d8210,0x4f5c86003e9994,0xfb268413cba19,0xfb268800030a2],[0x100202902a00a028,0x101501400100300c,0x27037024006023,0xfc420803fe980,0xeae261803e8982,0xfb075403ec9d0,0x4e524643aba217,0xfb266c13d7219,0xfb267403ec99c,8608],[0x101b074010073003,0x102c03401501c014,0x1a007006]])) (TN (
  TL [[0x100604b03000300a,0x102101603400e028,0x29026032,0xfd871c03ed1c3,0xea9283003ed1c9,0xfb404003ed00f,0xfb404c03ed011,0x4eb284c13aa113,0xffc65403ed014,0xfa466003f3997,0xfd878c03f61e2],[0x104c00300a031030,0x102102800602902c,0x26032034,0xea9c81803f61c3,0xea9a83003fe9c9,0xfd804003f600f,0xfd805003f6011,0x4e908503aab914,0xffa66003fe997,0xfd866c03ed199,0xfd867403f619c],[0x100300600100200a,0x1026033037004028,0x2b00701500e04d,0x4e5660013ad080,0x4eb872413ad8c9,0x4eba738139f1cc,0x4ebe74813af1d1,84058],[0x4d037028006001,0x4e565001393040,0x4ec250813b0042,0x4eb611c13b1145,0x4e7c52813ae147,0x4ecc5443aac9cb],[0x4e037028006001,0x4e5650013b4040,0x4e4450813b4842,0x4ed411c1391145,0x4ed852813b5947,20670801],[0x5004f02100e,0x4e585001388840,0x4ede50413b7041,0x4ee211813b8144,0x4e345241396946,0x4eea5343aad98b],[0x37028006001,0x4e5650013bb840,0x4ef250813bc042,0x4ef251413a5045,0x4ef651c13bd047,0x4efa52813be04a,0x4ef804413bb1cb],[0x100a001006028009,0x5301f033037,0xeab280413af9c1,0x4ef87183aae205,0x4efc62013bb206,0xfac53003eb149,0x4f0023813bf88d,0xfac56013c09d5]]) (
  TL [[0x101601503400c00a,0x1c019018037,0xfe25043aa5980,0x4f74214138c984,0xeaf6518139f985,0x4f9c63803ed94d,0x4e346481396990,0x4e34250138d193,0xeb1a76813e7994,61635035],[0x3704201c034015,0xea8a5001388840,0x4e440081390141,0x4f9e01c1396946,0xeb226303ac294b,20611471],[0x108104201b02c00d,0x3402106408d075,0xea9c70003f1040,0x4f7a21803ee806,0x102c5203ab8947,0xfd212c3abe98a,0xfba1303abc08b,0xeb0e53413d398c,0x4e9664013e818f,0xeb1864c13d3991,0xeb1c35c3ab9994],[0x101508e00600c00a,0x35016034,0xeb1e46c3aca119],[0x100a006001009003,0x100401502802100e,7,0x4e2222013959c0,20590984],[0x102802100600e001,55,0x4e585001388840],[0x103c05f01f00a009,0x101506000e001053,28678,0x4fa470413948c1,0xfb451413b4983,0xfa451813e99c5,0xfac52013ea1c6,0xfa453003ed14b,0xfac55413ea88e,0xfd256c03ed157],[0x108605104f00d021,144,0xfda50003e9840,0xfac50413c0881,0x108451003eb002,0xfa651c13b0986,0xfa602013d8187,0x4fb662c3ac194a,0x4ea264013ee1cf,0xfa654c3acaa10,0x4fc26683acb999]]))) (TN (TN (
  TL [[0x103202c02900300a,0x1015028010006030,0x36035016034,0xea8a47c3aa2110],[0x103602903002c00a,176178,0x4e5e6103aa01c2,0x4e5e21c3aa39c6,0x4e5e2241397888,0xffc534139888c,0xffa5441397990,0xea9635c3aa4993,61499866],[0x102c03b03a00a003,0x2b03e028006029,0x4e6671813991c3,0x4e5e72c13959c7,0xfaa54403f694e,0x4e683481396092,0x4e6e7483aa7912,0x4e7044c1396093,0x4e727501396094,0xeaa24541396095,0xfb455c139d1d5,4153691],[0x103e037028006001,59,0x4e68108139d840,0xea865143a9d942,0x4e7a51c139e047,0x4e7e544139f14a],[0x103202902c00a003,0x104201c034015041,43,0x4e6671813991c4,0x4e5e72c13959c9,0x4e8473803ea94e,0x4e8673c03e914f,0x4e6e3481396092,0x4e52748139c112,0x4e8834c1396093,0x4e8c74c13a2913,0x4e9075013a3894,0x4e927541396095,0xfaa56003f6956,0xfd856c03ed159],[0x2f04201c034015,0x4e941081388840,0x4e5210c13a5942,0x4e9811c1391143,0x4e9a1201396947,0x4e9e72c13a7148,0x4e5213c13a81cc,20613455],[0x104602903000a003,0x103202800604702c,0x2b043023034,0x4ea471813a91c4,0x4e5824813959c9,0x4e8e24c13a99d2,0xeaa444c13aa0d3,0x4e8e25013aa9d3,0xeaa645413a3895,0xfda55813ab1d5,4106584],[0x100e00104a00300a,0x102c032021028006,41,0xea8480c03f69c3,0xfda72403f69c7,0xffc7343aa0a09,0xfda04003f680f,0xeaaa44403f6811,0xfda0481394a11,0xfda04c13a8912,0xfce76003f6814,0xffc77003f69d9,0xfa477c03f69dd,4127200]]) (
  TL [[0x104205107500a003,0x1100d021064076,0x4e4421813999c0,0x10f4534138888b,0x4f6665013d3991,0x4f4e66813d98d7,0x4e2236c139109b],[0x106200a00701a009,0x100100507807701c,0x1100601500e,0x4e2a70803e9942,0xfa251413889c3,0x4e22618138e9c5,0xfb452c03ea948,0xfa6034139118c,0xfa855003e9952,0x4e2266003e8957],[0x107a00a010009006,0x101700e00507e015,512007,0x4f7670803ed942,0x4f7461413911c3,0x4f7861803f1146,0xeaea81813de9c6,0x4f8062c03f1148,0xfb654803f114c,0x4f8265c03f1155,0xeaee76c03f4958],[0x102c00608000a003,0x103304201c01b029,0x35081023034015,0xfc42143aa3a00,0xeadc64803e888e,0xfb66503abc993,0xfa465c3abd196,0xeaf636c3ab6999,0xeafa87c3abe0dd,0x4f5088000061a0,0x1a78400038e1,0x101a08813d3a21,0xeafe48803f4822,20595234],[0x100e00103702800a,0x2102001601f015,0xead660803ff180,0xfc861403ea183,0xfa661803ed886,0xfa822803ed889,0xeb047501396a13,0x4f8885c03ed817,0xeb0676403ed818,0x4f8a47003ed81c,0xfb677413cba1c,0xeb0a47c03ed81f,0x102478c3ac41e2],[0x103700102800a018,0x102301504201c01b,0x1a01000600c,0xfc421403fe980,0xfb661c3abc986,0xeb126603ac11cf,0xeb1687c03ed999,0x4f5c88813a6122],[0x100d03302c01b003,0x102106408a042,0xfaa0183aa51c0,0x102e52013bc886,0x4e2422c3abc94a,0xfac53413d398c,0x4f9065013e41cd,0x4f6e66413e40d7,0x4ef226c13d399a],[0x100600d02b00a019,0x104201c00e08c08b,0x700c014023015,0xeada61c03f4805,0xeb1264c3ac198f,0x4f9487c03ed994,0x4f9888413e5a20,0x4f9a8880010922]])) (TN (
  TL [[0x105905705800a009,0x105600100500e05a,0x7006015,0x4f0c70803eb142,0x4e3871403e8945,0x4f0e71803e8946,0xfb452c03eb148,0xfda03403e914c,0xfae55003eb152,0xfa255c03eb155,4098395],[0x1037006028001003,0xe03302600805c,0xeabc70c03ff003,0x10225243ab01c6,0xffc03803ea94c,0x4f2874413c99ce,4360536],[0x106004f02100e01f,0x100601500105f03c,7,0xfda50003eb040,0xfac50413ca881,0xffc51403eb142,0x4f2c61c03f6947,0xfac52013a6088,0x10b252c13cb988,0xfac55013cc1d0,20761044],[0x103300200100901f,0x100a00d01800c006,0x1b01901404f03c,0xfda7083ab0a01,0x625803ff188],[0x100300e00200900a,0x102b00600400105b,102494,0xfda7083aaea01,0x4f2e80c13cb202,4104646],[0x101900e00600900a,0x101f06100c02305d,20,0x10b27083aafa01,0x4f3a81813ce205,20517151],[0x1019006009060014,0x1f00a023001,0x4f3080803eb9c1,0x4f3281813cf205],[0x1003009006004002,0x700e00100500a,0x4f3e70c1393181,0x4f4061403ed145,0xeac881413d09c5,0x4e3e61803ea946,0xeaca81813bc9c6,0xeace74803eb152,0xfb455c03ea955,0xfc456c03eb158]]) (
  TL [[0x3701800c028006,0xffc50003ed840,0xfb011403ff002,0xeb0251813d5985,0xfb602013f1187,0xfb602c13e218a,0xfdc53013f188b,0x4fc07443acb20f,0x4fc876803ec155,20908507],[0x100101b00c021028,0x100603701500e014,0xb02002401f007,0xfd220c0419982,0xeb0e61803ea183,0xfc861c03ec087,0xfa822803ec988,0xeb1063003ec18a,0x102463803ec08e,0x4fd084c3acc212,0x4fc885c13f4a14,0x4fc28643acba18,0x4f3286c03e999b,0x4fd487003ec01c,0xfa66743acc91d,20761117],[0x106204201b00d021,0x109000e051,0xfda50003e9840,0x108451003eb141,0x4f0421403eb005,0xfa651c13e4186,0xfa602c3ac494a,0x4ea263413d718b,0x4fd26643acaa0d,20933018],[0x100601400d051019,0x101501c00e00102c,0x700c023,0x4fdc87c13ee20f,0x4fd288413f7a20,20761122],[0x101904202101400d,0x109008c00e051062,65557,0xfd850003e8840,0xeae661403ec141,0x4e5221803ec046,0x4f9462803ec947,0x4f9863003e880c,0x4fdc63c3acb98d,0x4fd264413f5190],[0x109206406100a009,0x100109509305e060,0x600401501000e,0x4fe270413948c1,0x4fe470803ea942,0x4e5271800038c6,0x12814403ea948,0x4e5276c03eb152],[0x102800c021064018,0x102301501c00e001,0xd007006,0x4fee87c13f020f,0x4fda88413fc220,0x4f328883acd922],[0x101b00c00d028006,0x10001015018037,0xffa50003ea040,0x4e966140419942,0x4f6e61803ec046,0xeb1662803ec148,0xfa803013a608b,0x4fd073413a608c,0x4fd465013fb993,20933013]])))
noncomputable def s40_h9 (i : Nat) : List Nat := s40_hT9.get [] i
noncomputable def s40_chk9 (j : Nat) : Bool := stOKF false s40_T s40_t 8 54 s40_st8 (s40_st9 j) (s40_h9 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s40_C9_0 : sp s40_chk9 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s40_C9_1 : sp s40_chk9 8 8 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s40_C9_2 : sp s40_chk9 8 16 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s40_C9_3 : sp s40_chk9 8 24 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s40_C9_4 : sp s40_chk9 8 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s40_C9_5 : sp s40_chk9 8 40 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s40_C9_6 : sp s40_chk9 8 48 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s40_C9_7 : sp s40_chk9 8 56 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s40_C9_8 : sp s40_chk9 1 64 := span_ok (by decide +kernel)
theorem s40_C9 : sp s40_chk9 65 0 := (range_split s40_C9_0 (range_split s40_C9_1 (range_split s40_C9_2 (range_split s40_C9_3 (range_split s40_C9_4 (range_split s40_C9_5 (range_split s40_C9_6 (range_split s40_C9_7 s40_C9_8))))))))
theorem s40_I9 : LevelNF false s40_T 9 65 s40_st9 := levelStepF s40_B s40_W s40_I8 s40_C9
noncomputable def s40_stT10 : BTree (Nat × Nat) := TN (
  TL [(0x400300200101e,0x2d008005),(0x400300b002001,0x2d008005),(0x4003002001063,0x2d008005),(0x400c003002001,0x2d008005),(0x4003002001039,0x2d008005),(0x4028003002001,0x2d008005),(0x5004003002001,0x2d022008),(0x5004003002001,0x2d00f008)]) (
  TL [(0x4003070002001,0x2d008005),(0x42004003002001,0x2d008005),(0x5004003002001,0x2d010008),(0x5004003002001,0x2d04b008),(0x5004003002001,0x4002d008)])
noncomputable def s40_st10 (i : Nat) : List Nat := getW swAt (s40_stT10.get (0,0) i)
noncomputable def s40_hT10 : BTree (List Nat) := TN (
  TL [[0xe00101a01000f,0x4e245081388842,0x4e2200c3a989c2,0x4e2c5143a991c3,0xea6a7143a9a185,0x4e225183a9c205,0xea6c7183a99986,0x4e3c51c3a9ba06,0x4e405201393048,0x4e445241390849,0x4e44530139394b,0x4e50534138904d,0x4e2c540138880e,0x4e221481388951,0x4e545503a9c952,0x4e2c55c1389155,0xea7656c1388958],[0x100e00103103002f,299080,0x4e56008138f040,0xea7c50c1396043,0x4e565143aa01c3,0xea887183aa1146,0xea7a5201395848,0x4e580243a9f9c8,0xea8672c3aa094b,0x4e56134139614c,0xea8e4343aa288d,0x4e80734139614d,0xea8c238139600e,0x4e827383aa410e,0xea9643c3aa488f,0x4e585403aa6890,0xea9c24413ab9d0,0x4eb07441396151,0xea9e5481396052,0xeaa45541395954,0x4e585603aa8957,61512027],[0x1052037006028001,61444,0xeaae8043aaa9c1,0xeab280c13b39c3,0x4eec7183aae205,0x4e4c11c3aaea06,0x4ed21241395947,0x4ec453013b0949,0x4ef653813b704e,0xeabe74813b6151,20713816],[0x1008055054001028,294926,0x4e565001390040,0x4f0850c13c1843,0x4f0851813c2945,0x4e401201390147,0x4f105203ab1088,0x4ede12413a0188,0x4f1452c13c4949,0x4f1853813c594c,0x4f1814813a5951,0x4f1c74813c6952,0x4e9655013c7894,0x4e9655413c81d4,0x4f2455c13c89d5,0x4e9656c13c6158],[0x100406104f02100e,15,0xeaca7083ab21c1,0x4e4211c13cd1c5,0x4ed21201396147,0x4f3652c13c1948,0xead25343ab384d,0xeada5503ab5950],[0x100402a069001028,14,0xea7a5001394040,0x4e405043a9f980,0xeade2081393042,0x4e8060813cb142,0xeae250c3ab4843,0xeae651813d3145,0x4e5a52c1396809,0xeaea538138914c,0x4e245443abc1ce,0x4f587481396812,0xeaf27501396954,0x4f5e7541389155,0xeaf65601396957,61598043],[0x1048034010023028,0xe079073,0x4e565001393840,0x4f3610813c2941,0xeafe51813d8942,0x4ee012013d3147,0xeb0462813d9148,0xeb0822c138c84b,0x4eae62c13cd94b,0x4f6a53413da14c,0x4f3654013db18f,0x4f6e54413c8190,0x4f7065013cd814,0x4f3656c13cd955,20826587],[0x1048034010028023,0xe089035,0xea82500138b040,0x4f145043aa1980,0xeae85083ab5842,0x4f741143ac1184,0x4f845143ac2885,0xeb0e51813ab985,0x4e340201396947,0xeb125343ac014c,0xeaf26401396950,0xeb1c64c3ac5951,0x4f92650138d014,0xeb2235c3ac7955,0xeb2c7683ac9917,0x4fa276c3acb95b]]) (
  TL [[0x102802100600e001,0xf004037,0x4e585001388840,0xeb3461c3acc981,0xeb368443ace210],[0x102808f00e021001,34,0xea9e5003a9c840,0x4f185043aaf881,0xeaee6083abb142,0xeb3a20c13b4843,0x4f1c60c13eb143,0xeb1451813da945,0xeaf061c3aba947,0x4fae5203ab0088,0xeb3c22413ec049,0x4f5862413ec949,0x4fb45303ac494b,0x4ea25443ad01d0,0x4fca5503ad11d1,0xeb3e7543ad09d4,0x4fcc75c13a8957,0x4fce76013a8958,61675867],[0x1034023001006028,0x1a00400e037091,0x4e565001395040,0xeaf85083ab6842,0x4f2061413db184,0x4eea1203ac8146,0xeaf262c13f5948,0xeb4073413f614c,0x4fcc6503ad3193,0xeb547683ad3955,20939227],[0x101002802100e023,0x96048034,0xeaa2500138b040,0x4f6250813c9141,0xeb562141394845,0x4f7061413f9945,0x4e5a51c3ac6146,0xeb1c62813a7148,0x4fea22c13fa04b,0x4f9262c13e694b,0x4fca53413fb14c,0xeb4c63c3ad098d,0x4fcc64013cc950,0xeb607683ad6951,0x4ff276c139495b],[0x101a028010021023,0x4209c049048034,0xeaa65003a9d840,0xeafc50813a5941,0x4e521183aca985,0x4f365183ad8886,0xeafa51c13dc986,0xeb2c62813a7148,0xeb6423013a604c,0x4fa263013e614c,0xeb5463c3ad194d,0x4fd25443ad7990,0xeb6064c13f8191,0x4e525543ad4994,20957589]])
noncomputable def s40_h10 (i : Nat) : List Nat := s40_hT10.get [] i
noncomputable def s40_chk10 (j : Nat) : Bool := stOKF false s40_T s40_t 9 65 s40_st9 (s40_st10 j) (s40_h10 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s40_C10_0 : sp s40_chk10 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s40_C10_1 : sp s40_chk10 5 8 := span_ok (by decide +kernel)
theorem s40_C10 : sp s40_chk10 13 0 := (range_split s40_C10_0 s40_C10_1)
theorem s40_I10 : LevelNF false s40_T 10 13 s40_st10 := levelStepF s40_B s40_W s40_I9 s40_C10
noncomputable def s40_stT11 : BTree (Nat × Nat) := 
  TL [(0x5004003002001,184328)]
noncomputable def s40_st11 (i : Nat) : List Nat := getW swAt (s40_stT11.get (0,0) i)
noncomputable def s40_hT11 : BTree (List Nat) := 
  TL [[0xf072049048,0xea665003a98840,0xea6e5043a9a841,0xea785083a9c842,0xea805143a9e944,0xea765183a9d046,0xea7051c3a9b047,0xea7c5283a9f949,0xea8652c3aa084b,0xea905383aa294d,0xea8c5443aa3950,61491540]]
noncomputable def s40_h11 (i : Nat) : List Nat := s40_hT11.get [] i
noncomputable def s40_chk11 (j : Nat) : Bool := stOKF false s40_T s40_t 10 13 s40_st10 (s40_st11 j) (s40_h11 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s40_C11 : sp s40_chk11 1 0 := span_ok (by decide +kernel)
theorem s40_I11 : LevelNF false s40_T 11 1 s40_st11 := levelStepF s40_B s40_W s40_I10 s40_C11
theorem s40_L : LowN false s40_R s40_T 12 := lowSearchF s40_B s40_I11 (by omega) (by decide +kernel)

def stopT : Nat := s0_T
theorem stopB : baseOK stopT [0, 1, 2, 3, 4, 5, 6] s0_E = true := s0_B
theorem stopL : LowN true [0, 1, 2, 3, 4, 5, 6] stopT 11 := s0_L
def target : (Fin 7 → Bool) → Bool := fun x => (mk128 1229782998376976671 1230908898321830751 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5,6]
def graph : Sig := W stopT
theorem graph_proper : proper graph := (baseOK_ok stopB).prop
def sample (r : Row) (i : Fin 7) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 7 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [←theList,List.map_ofFn]; rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r (neg graph) = target (sample r) := by unfold target; decide +kernel
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sampled]; rfl
theorem physical_true (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x)=target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k theInputs.toFinset := by
  have b := baseOK_ok stopB
  have goalEq : (execute C.gates theInputs).getD C.output zero = neg graph := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j,hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)
  have out := get_rep (u:=true) (execute C.gates theInputs) C.output
  rw [goalEq] at out; unfold Repr at out; rw [nrm_neg] at out
  have pg : bit 0 graph = false := by change bit 0 (W stopT) = false; have := b.plain; unfold plainWord at this; simpa using this
  rw [nrm_id pg] at out
  obtain ⟨k,S,hk,run,sub⟩ := extract (u:=true) C.gates theInputs legal (by simp) graph_proper (out.resolve_right (fun h => h graph_proper))
  have ns : theInputs.all plainWord = true := b.plainR
  rw [nrm_map ns] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r,s,hd,iso⟩ := b.ess a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5,6] stopT L) : ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit; omega
theorem mtopL : LowN false [0, 1, 2, 3, 4, 5, 6] stopT 12 := s40_L
theorem hmon_step (r1 r2 : Row) (gs : List Gate) (w : List Sig)
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hnm : ∀ g ∈ gs, isNot g = false)
    (hw : ∀ a ∈ w, bit r1 a = true → bit r2 a = true) :
    ∀ a ∈ execute gs w, bit r1 a = true → bit r2 a = true := by
  induction gs generalizing w with
  | nil => exact hw
  | cons g gs ih =>
    apply ih (w ++ [gv w g]) (fun x hx => hleg x (by simp [hx])) (fun x hx => hnm x (by simp [hx]))
    intro a ha h1; rcases List.mem_append.mp ha with ha | ha
    · exact hw a ha h1
    · rw [List.mem_singleton.mp ha] at h1 ⊢
      have hgl := hleg g (by simp); have hgn := hnm g (by simp)
      have hgd : ∀ i, bit r1 (w.getD i zero) = true → bit r2 (w.getD i zero) = true := by
        intro i hi; rw [List.getD_eq_getElem?_getD] at hi ⊢; cases hx : w[i]? with
        | none => rw [hx] at hi; simp [bit_zero] at hi
        | some v => rw [hx] at hi; exact hw v (List.mem_of_getElem? hx) hi
      obtain ⟨op, ins⟩ := g; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hgl
      rcases hgl.1 with rfl | rfl | rfl
      · rcases ins with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · simp [gv, bit_one]
        · simp [gv, bit_prime, bit_one] at h1 ⊢; exact hgd i h1
        · simp [gv, bit_prime, bit_one] at h1 ⊢; exact ⟨hgd i h1.1, hgd j h1.2⟩
        · have := hgl.2; simp at this
      · rcases ins with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · simp [gv, bit_zero] at h1
        · simp [gv, bit_prime, bit_zero] at h1 ⊢; exact hgd i h1
        · simp [gv, bit_prime, bit_zero] at h1 ⊢; rcases h1 with h1 | h1; exact Or.inl (hgd i h1); exact Or.inr (hgd j h1)
        · have := hgl.2; simp at this
      · simp [isNot] at hgn
theorem execute_append (gs1 gs2 : List Gate) (w : List Sig) :
    execute (gs1 ++ gs2) w = execute gs2 (execute gs1 w) := by
  induction gs1 generalizing w with
  | nil => rfl
  | cons g gs1 ih => exact ih (w ++ [gv w g])
theorem split_one_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧ (∀ q ∈ pre, isNot q = false) ∧ (∀ q ∈ post, isNot q = false) := by
  induction gs with
  | nil => simp at h
  | cons g gs ih =>
    cases hg : isNot g
    · rw [List.countP_cons, hg] at h; simp at h
      obtain ⟨pre, g', post, rfl, hg', hpre, hpost⟩ := ih h
      refine ⟨g :: pre, g', post, rfl, hg', ?_, hpost⟩
      intro q hq; rcases List.mem_cons.mp hq with rfl | hq; exact hg; exact hpre q hq
    · rw [List.countP_cons, hg] at h; simp at h
      refine ⟨[], g, gs, rfl, hg, by simp, ?_⟩
      exact h
theorem getD_mon {w : List Sig} {r1 r2 : Row} {i : Nat}
    (hw : ∀ a ∈ w, bit r1 a = true → bit r2 a = true) (h1 : bit r1 (w.getD i zero) = true) :
    bit r2 (w.getD i zero) = true := by
  rw [List.getD_eq_getElem?_getD] at h1 ⊢; cases hx : w[i]? with
  | none => rw [hx] at h1; simp [bit_zero] at h1
  | some v => rw [hx] at h1; exact hw v (List.mem_of_getElem? hx) h1
theorem in_0_false : ∀ a ∈ theInputs, bit ⟨0,by omega⟩ a = false := by
  intro a ha; simp only [theInputs, rootsW, List.map, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [bit_W]; decide)
theorem in_0_le (r : Row) : ∀ a ∈ theInputs, bit ⟨0,by omega⟩ a = true → bit r a = true := fun a ha h1 => by rw [in_0_false a ha] at h1; exact Bool.noConfusion h1
theorem in_127_true : ∀ a ∈ theInputs, bit ⟨127,by omega⟩ a = true := by
  intro a ha; simp only [theInputs, rootsW, List.map, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [bit_W]; decide)
theorem in_le_127 (r : Row) : ∀ a ∈ theInputs, bit r a = true → bit ⟨127,by omega⟩ a = true := fun a ha _ => in_127_true a ha
theorem g_bit0 : bit ⟨0,by omega⟩ graph = false := by unfold graph; rw [bit_W]; decide
theorem g_bit127 : bit ⟨127,by omega⟩ graph = true := by unfold graph; rw [bit_W]; decide
theorem tooSmall (h : PEqualNP.MetaComplexity.HasCircuitSize 7 target 12) : False := by
  classical
  obtain ⟨C,legal,hs,correct⟩ := h
  have hs' : C.gates.length ≤ 12 := hs
  have goalEq : (execute C.gates theInputs).getD C.output zero = neg graph := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j,hj⟩
    exact (theEval C legal C.output r).trans ((correct (sample r)).trans (theTable r).symm)
  have hsum : C.gates.countP isNot + C.gates.countP (fun g => !isNot g) = C.gates.length := by
    induction C.gates with
    | nil => rfl
    | cons g gs ih => cases hg : isNot g <;> simp [List.countP_cons, hg] <;> omega
  by_cases hge2 : 2 ≤ C.gates.countP isNot
  · obtain ⟨k,hk,run⟩ := physical_true C legal correct
    exact excludes (u:=true) (L:=11) stopL k (by omega) run
  · by_cases h0 : C.gates.countP isNot = 0
    · have hnm : ∀ g ∈ C.gates, isNot g = false := by
        intro g hg; cases hgn : isNot g; rfl; exfalso
        have := List.countP_pos_iff.mpr ⟨g, hg, hgn⟩; omega
      have hout := hmon_step ⟨0,by omega⟩ ⟨127,by omega⟩ C.gates theInputs legal hnm (in_0_le ⟨127,by omega⟩)
      have h1 : bit ⟨0,by omega⟩ ((execute C.gates theInputs).getD C.output zero) = true := by rw [goalEq, bit_neg, g_bit0]; rfl
      have h2 := getD_mon hout h1; rw [goalEq, bit_neg, g_bit127] at h2; exact Bool.noConfusion h2
    · have h1 : C.gates.countP isNot = 1 := by omega
      obtain ⟨pre, g, post, hgs, hgn, hpre, hpost⟩ := split_one_not C.gates h1
      have hlen_pre : pre.length ≤ 11 := by
        have := congrArg List.length hgs; simp at this; omega
      have hleg_pre : ∀ q ∈ pre, q.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 := fun q hq => legal q (hgs ▸ by simp [hq])
      have hleg_post : ∀ q ∈ post, q.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 := fun q hq => legal q (hgs ▸ by simp [hq])
      have hleg_g : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2 := legal g (hgs ▸ by simp)
      have hg_op : g.op = GateOp.not := by cases ho : g.op <;> simp [isNot, ho] at hgn ⊢
      have hex : execute C.gates theInputs = execute post (execute pre theInputs ++ [gv (execute pre theInputs) g]) := by
        rw [hgs, execute_append]; rfl
      obtain ⟨op, ins⟩ := g; simp only [] at hg_op; subst hg_op
      cases ins with
      | nil =>
        have hstep : ∀ a ∈ execute pre theInputs ++ [gv (execute pre theInputs) ⟨.not, []⟩], bit ⟨0,by omega⟩ a = true → bit ⟨127,by omega⟩ a = true := by
          intro a ha h0a; rcases List.mem_append.mp ha with ha | ha
          · exact hmon_step ⟨0,by omega⟩ ⟨127,by omega⟩ pre theInputs hleg_pre hpre (in_0_le ⟨127,by omega⟩) a ha h0a
          · rw [List.mem_singleton.mp ha]; simp [gv, neg_laws, bit_one]
        have hout := hmon_step ⟨0,by omega⟩ ⟨127,by omega⟩ post _ hleg_post hpost hstep
        have hb1 : bit ⟨0,by omega⟩ ((execute post (execute pre theInputs ++ [gv (execute pre theInputs) ⟨.not, []⟩])).getD C.output zero) = true := by
          rw [←hex, goalEq, bit_neg, g_bit0]; rfl
        have hb2 := getD_mon hout hb1; rw [←hex, goalEq, bit_neg, g_bit127] at hb2; exact Bool.noConfusion hb2
      | cons i rest =>
        have hgv : gv (execute pre theInputs) ⟨.not, i :: rest⟩ = neg ((execute pre theInputs).getD i zero) := rfl
        have heq_a : (execute pre theInputs).getD i zero = graph := by
          apply bit_ext; intro r
          have h0r := hmon_step ⟨0,by omega⟩ r pre theInputs hleg_pre hpre (in_0_le r)
          have hr63 := hmon_step r ⟨127,by omega⟩ pre theInputs hleg_pre hpre (in_le_127 r)
          cases hgr : bit r graph
          · cases har : bit r ((execute pre theInputs).getD i zero)
            · rfl
            · exfalso
              have ha63 := getD_mon hr63 har
              have hstep : ∀ v ∈ execute pre theInputs ++ [gv (execute pre theInputs) ⟨.not, i :: rest⟩], bit r v = true → bit ⟨127,by omega⟩ v = true := by
                intro v hv hrv; rcases List.mem_append.mp hv with hv | hv
                · exact hr63 v hv hrv
                · rw [List.mem_singleton.mp hv, hgv, bit_neg, har] at hrv; exact Bool.noConfusion hrv
              have hout := hmon_step r ⟨127,by omega⟩ post _ hleg_post hpost hstep
              have hb1 : bit r ((execute post (execute pre theInputs ++ [gv (execute pre theInputs) ⟨.not, i :: rest⟩])).getD C.output zero) = true := by
                rw [←hex, goalEq, bit_neg, hgr]; rfl
              have hb2 := getD_mon hout hb1; rw [←hex, goalEq, bit_neg, g_bit127] at hb2; exact Bool.noConfusion hb2
          · cases har : bit r ((execute pre theInputs).getD i zero)
            · exfalso
              have ha0 : bit ⟨0,by omega⟩ ((execute pre theInputs).getD i zero) = false := by
                cases h0a : bit ⟨0,by omega⟩ ((execute pre theInputs).getD i zero)
                · rfl
                · have := getD_mon h0r h0a; rw [har] at this; exact Bool.noConfusion this
              have hstep : ∀ v ∈ execute pre theInputs ++ [gv (execute pre theInputs) ⟨.not, i :: rest⟩], bit ⟨0,by omega⟩ v = true → bit r v = true := by
                intro v hv h0v; rcases List.mem_append.mp hv with hv | hv
                · exact h0r v hv h0v
                · rw [List.mem_singleton.mp hv, hgv, bit_neg, har]; rfl
              have hout := hmon_step ⟨0,by omega⟩ r post _ hleg_post hpost hstep
              have hb1 : bit ⟨0,by omega⟩ ((execute post (execute pre theInputs ++ [gv (execute pre theInputs) ⟨.not, i :: rest⟩])).getD C.output zero) = true := by
                rw [←hex, goalEq, bit_neg, g_bit0]; rfl
              have hb2 := getD_mon hout hb1; rw [←hex, goalEq, bit_neg, hgr] at hb2; exact Bool.noConfusion hb2
            · rfl
        have b := baseOK_ok stopB
        have out := get_rep (u:=false) (execute pre theInputs) i
        rw [heq_a] at out; unfold Repr at out; simp only [nrm_false] at out
        obtain ⟨k, S, hk, run, sub⟩ := extract (u:=false) pre theInputs hleg_pre (fun _ => hpre) graph_proper (out.resolve_right (fun h => h graph_proper))
        have ns : theInputs.all plainWord = true := b.plainR
        rw [nrm_map ns] at sub
        have eq : S = theInputs.toFinset := by
          ext a; constructor
          · exact fun h => List.mem_toFinset.mpr (sub a h)
          · intro ha; obtain ⟨r, s, hd, iso⟩ := b.ess a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
        have le := List.countP_le_length (p := fun g => !isNot g) (l := pre)
        exact excludes (u:=false) (L:=12) mtopL k (by omega) (eq ▸ run)

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 16]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 17]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [18]⟩], 19⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 13 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by unfold target; decide +kernel⟩

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 13 ≤ t := by
  intro t h
  by_contra! small
  obtain ⟨C, legal, size, eval⟩ := h
  exact tooSmall ⟨C, legal, by omega, eval⟩

end PEqualNP.Outside.V_meta_96931__k13_aux

theorem PEqualNP.Outside.V_meta_96931__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685492237259257540487139055424181087 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685492237259257540487139055424181087 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_96931__k13_aux.upper, PEqualNP.Outside.V_meta_96931__k13_aux.lower⟩
