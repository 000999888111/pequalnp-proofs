import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_112185__k12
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
def W (a : Nat) : Sig := BitVec.ofNat 128 a
def full : Nat := 0xffffffffffffffffffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccccccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000ffff0000ffff0000
  | 5 => 0xffffffff00000000ffffffff00000000
  | _ => 0xffffffffffffffff0000000000000000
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
  Nat.beq m 0 || Nat.beq m d || (bif u then P.any (fun x => Nat.beq x m || Nat.beq x (Nat.xor d m)) else P.any (Nat.beq m))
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
  rw [←rf_land dom v]
  cases u
  · simp only [av,Bool.cond_false,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h]; exact hP x hx
  · simp only [av,Bool.cond_true,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h | h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [←Nat.eq_of_beq_eq_true h]; exact hP x hx
    · have e := hP x hx
      rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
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
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) : CutV → Bool
  | (d, L, p, P) =>
    let kp := Nat.add k p
    Nat.blt kp (Nat.add L (Nat.add rest.length 3)) &&
    let sc := Nat.add L (Nat.add (Nat.add (sumc d rest) (cn d z)) (Nat.add (keepC d ka a) (keepC d kb b)))
    Nat.blt kp sc &&
    (bif av u d P z then true else Nat.blt (Nat.add kp 1) sc && av u d P a && av u d P b) &&
    keepB u d P ka a && keepB u d P kb b && rest.all (av u d P)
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
  rcases c with ⟨d,L,p,P⟩
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩ := hc
  simp only [cutEval,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨_,⟨⟨⟨⟨hkp,hzb⟩,h2⟩,h3⟩,h1⟩⟩ := h
  have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' P ∧ Available u bank' (RF f (nb o a b)) ∧
      k + q < L + ((sumc d rest + cn d (nb o a b)) + (keepC d ka a + keepC d kb b)) := by
    cases hz : av u d P (nb o a b)
    · rw [hz,Bool.cond_false,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at hzb
      obtain ⟨next,n1,n2,n3,_⟩ := pay_nb o a b ho hr hP (av_ok dom hP hzb.1.2) (av_ok dom hP hzb.2)
      exact ⟨_,next,n1,n2,n3,hzb.1.1⟩
    · exact ⟨_,bank,hr,hP,av_ok dom hP hz,Nat.blt_eq.mp hkp⟩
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
  dsimp at *; omega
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
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0,0,[])
  (s.1,s.2.1,c.2.length,mkPool u (initPool s.1 s.2.2) c.2)
inductive RTree (α : Type)
  | empty
  | leaf (v : α)
  | node (l r : RTree α)
def RTree.get? {α : Type} : RTree α → Nat → Option α
  | .empty, _ => none
  | .leaf v, _ => some v
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get? (Nat.shiftRight i 1) else r.get? (Nat.shiftRight i 1)
def RTree.All {α : Type} (P : α → Prop) : RTree α → Prop
  | .empty => True
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P
theorem RTree.get_all {α : Type} {P : α → Prop} {t : RTree α} (h : t.All P) {i : Nat} {v : α}
    (hg : t.get? i = some v) : P v := by
  induction t generalizing i with
  | empty => cases hg
  | leaf x => cases hg; exact h
  | node l r ihl ihr =>
    unfold RTree.get? at hg
    cases hb : Nat.beq (Nat.land i 1) 0
    · rw [hb, Bool.cond_false] at hg; exact ihr h.2 hg
    · rw [hb, Bool.cond_true] at hg; exact ihl h.1 hg
def RTree.allB {α : Type} (p : α → Bool) : RTree α → Bool
  | .empty => true
  | .leaf v => p v
  | .node l r => l.allB p && r.allB p
theorem RTree.allB_ok {α : Type} {p : α → Bool} {t : RTree α} (h : t.allB p = true) :
    t.All (fun v => p v = true) := by
  induction t with
  | empty => trivial
  | leaf v => exact h
  | node l r ihl ihr =>
    simp only [RTree.allB, Bool.and_eq_true] at h
    exact ⟨ihl h.1, ihr h.2⟩
def RTree.map {α β : Type} (f : α → β) : RTree α → RTree β
  | .empty => .empty
  | .leaf v => .leaf (f v)
  | .node l r => .node (l.map f) (r.map f)
theorem RTree.all_map {α β : Type} {f : α → β} {P : α → Prop} {Q : β → Prop} {t : RTree α}
    (ht : t.All P) (hf : ∀ x, P x → Q (f x)) : (t.map f).All Q := by
  induction t with
  | empty => trivial
  | leaf v => exact hf v ht
  | node l r ihl ihr => exact ⟨ihl ht.1, ihr ht.2⟩
inductive BTree (α : Type)
  | leaf (xs : List α)
  | node (l r : BTree α)
def BTree.get {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get (Nat.shiftRight i 1) else r.get (Nat.shiftRight i 1)
def h6Aux (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    let v := Nat.land (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 61) (Nat.xor (Nat.shiftRight x 97) (Nat.shiftRight x 117)))) 63
    h6Aux (Nat.land (Nat.xor (Nat.mul acc 3) v) 63) xs
def h6 (s : List Nat) : Nat := h6Aux 0 s
abbrev Tabs := Nat × Nat × RTree CutV × RTree (Nat × Nat) × RTree KwD
def Tabs.nc (t : Tabs) : Nat := t.1
def Tabs.ns (t : Tabs) : Nat := t.2.1
def Tabs.cuts (t : Tabs) : RTree CutV := t.2.2.1
def Tabs.seps (t : Tabs) : RTree (Nat × Nat) := t.2.2.2.1
def Tabs.kws (t : Tabs) : RTree KwD := t.2.2.2.2
abbrev StP := List Nat × List Nat
def hintOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.beq i 0 then
    let kid := kidN rest a b z ka kb
    (next.get (h6 kid)).any (fun p => beqL kid p.1)
  else bif Nat.blt (i - 1) t.ns then (match t.seps.get? (i - 1) with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt (i - 1 - t.ns) t.nc then (match t.cuts.get? (i - 1 - t.ns) with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else (match t.kws.get? (i - 1 - t.ns - t.nc) with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
def kidOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  hints.any (hintOK u k next t rest a b z kk.1 kk.2)
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  (opsOf u).all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      keeps.all (kidOK u k next t p.2.2 hints p.1 p.2.1 z)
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
def stOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : List Nat × List Nat) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  (pairs st.1).all (fun pr => pairOK u k next t st.1 pr st.2)
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  t.cuts.All (CutP u R T) ∧ t.seps.All (fun q => sepOK T q = true) ∧ t.kws.All (fun q => kwOK T q = true)
theorem TabsP.c {u R T t} (h : TabsP u R T t) : t.cuts.All (CutP u R T) := h.1
theorem TabsP.s {u R T t} (h : TabsP u R T t) : t.seps.All (fun q => sepOK T q = true) := h.2.1
theorem TabsP.k {u R T t} (h : TabsP u R T t) : t.kws.All (fun q => kwOK T q = true) := h.2.2
theorem cutsGoodT {u R T} {Z : List SliceD} {C : RTree (Nat × List (Nat × Nat × Nat))}
    (hZ : ∀ s ∈ Z, SliceN u R T s)
    (hC : C.allB (fun c => Nat.blt c.1 Z.length) = true) : (C.map (mkCut u Z)).All (CutP u R T) := by
  refine RTree.all_map (RTree.allB_ok hC) ?_
  intro q hq
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using hq
  have hm : Z.getD q.1 (0,0,[]) ∈ Z := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0,0,[])).1 (Z.getD q.1 (0,0,[])).2.2) := by
    intro v hv'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩ := mkPool_ok q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  refine ⟨f,roots,bank,dom,nc,?_,b2,lo⟩
  simpa [mkCut] using b1
def LevelNT (u : Bool) (T k : Nat) (D : BTree StP) : Prop :=
  ∀ b, ∀ p ∈ D.get b, Impossible u (W T) k ((p.1).map W).toFinset
theorem stStep {u R T E t k next st} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : LevelNT u T k next)
    (h : stOK u T t k next st = true) : Impossible u (W T) (k+1) (st.1.map W).toFinset := by
  have b := baseOK_ok hB
  simp only [stOK,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨ha,hT⟩,hz⟩ := h
  obtain ⟨nd,ndW⟩ := asc_nodup ha
  have lt := (asc_ok ha).2
  have hTm : W T ∉ st.1.map W := by
    intro hm
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hm
    have := W_inj (lt x hx) b.lt e
    subst this
    have : mem1 x st.1 = true := List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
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
  have hx : pairOK u k next t st.1 p st.2 = true := List.all_eq_true.mp hz p hp
  have core : ∀ (o : Nat) (ja jb : Bool), allowed u o → W (nb o p.1 p.2.1) = bin d (W a) (W c) →
      (p.2.2.length + (bl ja + bl jb) ≤ k) →
      Impossible u (W T) k (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).toFinset := by
    intro o ja jb ho4 hW hl
    have hf := List.all_eq_true.mp hx o (inOps ho4)
    simp only [Bool.or_eq_true] at hf
    have pm (v : Nat) : v ∈ st.1 ↔ v = p.1 ∨ v = p.2.1 ∨ v ∈ p.2.2 := by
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
    have hk := List.all_eq_true.mp hf (ja,jb) (by cases ja <;> cases jb <;> simp [keeps])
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
    rcases hk with hk | hk
    · exfalso
      rw [Nat.blt_eq] at hk
      have : k < p.2.2.length + (bl ja + bl jb) + 0 := hk
      omega
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hk
      unfold hintOK at hi
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^128 := by
        intro x hx
        have hx' : x = nb o p.1 p.2.1 ∨ x ∈ st.1 := by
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
      cases h0 : Nat.beq i 0
      · rw [h0,Bool.cond_false] at hi
        cases h1 : Nat.blt (i - 1) t.ns
        · rw [h1,Bool.cond_false] at hi
          cases h2 : Nat.blt (i - 1 - t.ns) t.nc
          · rw [h2,Bool.cond_false] at hi
            cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some q =>
              rw [hg] at hi
              simp only [Bool.and_eq_true,Bool.not_eq_true'] at hi
              obtain ⟨⟨hu,hlen⟩,hkw⟩ := hi
              rw [←kid_fin]
              have sz := Nat.eq_of_beq_eq_true hlen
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
              subst hu
              exact kw_sound nd' sz sub q (RTree.get_all ht.k hg) hkw
          · rw [h2,Bool.cond_true] at hi
            cases hg : t.cuts.get? (i - 1 - t.ns) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some c =>
              rw [hg] at hi
              exact cut_sound (RTree.get_all ht.c hg) (opk ho4) nk hi
        · rw [h1,Bool.cond_true] at hi
          cases hg : t.seps.get? (i - 1) with
          | none => rw [hg] at hi; exact Bool.noConfusion hi
          | some q =>
            rw [hg] at hi
            exact sep_sound (RTree.get_all ht.s hg) hi
      · rw [h0,Bool.cond_true] at hi
        obtain ⟨q, hq, e⟩ := List.any_eq_true.mp hi
        rw [←kid_fin, beqL_ok e]
        exact hn _ q hq
  have rp : (((st.1.map W).erase (W a)).erase (W c)).Perm (p.2.2.map W) := by
    have e : (W a :: W c :: p.2.2.map W).Perm (st.1.map W) := by
      rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact perm.map W
      · exact (List.Perm.swap _ _ _).trans (perm.map W)
    have e1 := e.erase (W a)
    rw [List.erase_cons_head] at e1
    have e2 := e1.erase (W c)
    rw [List.erase_cons_head] at e2
    exact e2.symm
  have lenr : (((st.1.map W).erase (W a)).erase (W c)).length = p.2.2.length := by
    rw [rp.length_eq,List.length_map]
  have fits : p.2.2.length + (bl ka + bl kb) ≤ k := by
    have h := hlen
    unfold childTwo at h
    cases ka <;> cases kb <;> simp [kept,lenr] at h <;> simp [bl] <;> omega
  rw [Nat.add_sub_cancel]
  rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have r := core d ka kb hd (W_nb _ _ _) fits
    have e : (childTwo (st.1.map W) (W p.1) (W p.2.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).toFinset := by
      unfold childTwo kidW
      rw [W_nb]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff]
    rw [e]
    exact r
  · have hfl := flip_flip hd
    have r := core (flipOp d) kb ka hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) (by omega)
    have e : (childTwo (st.1.map W) (W p.2.1) (W p.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb (flipOp d) p.1 p.2.1) kb ka).toFinset := by
      unfold childTwo kidW
      rw [W_nb,bin_flip hd]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff] <;> tauto
    rw [e]
    exact r
def bad2 (f : Nat → Bool) : List Nat → Option (List Nat)
  | [] => some []
  | x :: xs =>
    match bad2 f xs with
    | none => none
    | some bs =>
      bif f x then some bs
      else match bs with
        | [] => some [x]
        | [y] => some [x, y]
        | _ => none
theorem bad2_ok {f : Nat → Bool} {l bs : List Nat} (h : bad2 f l = some bs) :
    ∀ x ∈ l, x ∉ bs → f x = true := by
  induction l generalizing bs with
  | nil => intro x hx; cases hx
  | cons a xs ih =>
    unfold bad2 at h
    cases hb : bad2 f xs with
    | none => rw [hb] at h; cases h
    | some bs' =>
      rw [hb] at h; dsimp at h
      cases hfa : f a
      · rw [hfa, Bool.cond_false] at h
        cases bs' with
        | nil =>
          injection h with h; subst h; intro x hx hnx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact False.elim (hnx (by simp))
          · exact ih hb x hx (by simp)
        | cons y ys =>
          cases ys with
          | nil =>
            injection h with h; subst h; intro x hx hnx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact False.elim (hnx (by simp))
            · exact ih hb x hx (fun hxy => hnx (by simp at hxy ⊢; right; exact hxy))
          | cons _ _ => cases h
      · rw [hfa, Bool.cond_true] at h
        injection h with h; subst h; intro x hx hnx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hfa
        · exact ih hb x hx hnx
def allIn2 (a b : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => (Nat.beq x a || Nat.beq x b) && allIn2 a b xs
theorem allIn2_ok {a b : Nat} {bs : List Nat} (h : allIn2 a b bs = true) :
    ∀ x ∈ bs, x = a ∨ x = b := by
  induction bs with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    simp only [allIn2, Bool.and_eq_true, Bool.or_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true
    · exact ih h.2 x hx
theorem not_mem1_ok {x : Nat} {l : List Nat} (h : !(mem1 x l) = true) : x ∉ l := by
  intro hm
  have : mem1 x l = true := List.any_eq_true.mpr ⟨x, hm, Nat.beq_refl x⟩
  rw [this] at h; exact Bool.noConfusion h
theorem sumc_perm {d : Nat} {l1 l2 : List Nat} (hp : l1.Perm l2) : sumc d l1 = sumc d l2 := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [sumc, ih]
  | swap x y l => simp only [sumc, Nat.add_eq]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
def splitHints (t : Tabs) : List Nat → Bool × List (Nat × Nat) × List CutV × List KwD
  | [] => (false, [], [], [])
  | i :: hs =>
    let r := splitHints t hs
    bif Nat.beq i 0 then (true, r.2.1, r.2.2.1, r.2.2.2)
    else bif Nat.blt (i - 1) t.ns then
      match t.seps.get? (i - 1) with
      | some q => (r.1, q :: r.2.1, r.2.2.1, r.2.2.2)
      | none => r
    else bif Nat.blt (i - 1 - t.ns) t.nc then
      match t.cuts.get? (i - 1 - t.ns) with
      | some c => (r.1, r.2.1, c :: r.2.2.1, r.2.2.2)
      | none => r
    else
      match t.kws.get? (i - 1 - t.ns - t.nc) with
      | some q => (r.1, r.2.1, r.2.2.1, q :: r.2.2.2)
      | none => r
theorem splitHints_ok {t : Tabs} {hs : List Nat} :
    ((splitHints t hs).1 = true → ∃ i ∈ hs, Nat.beq i 0 = true) ∧
    (∀ q ∈ (splitHints t hs).2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = true ∧ t.seps.get? (i - 1) = some q) ∧
    (∀ c ∈ (splitHints t hs).2.2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = true ∧ t.cuts.get? (i - 1 - t.ns) = some c) ∧
    (∀ q ∈ (splitHints t hs).2.2.2, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = false ∧ t.kws.get? (i - 1 - t.ns - t.nc) = some q) := by
  induction hs with
  | nil => simp [splitHints]
  | cons i hs ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    have lift0 : (splitHints t hs).1 = true → ∃ j ∈ i :: hs, Nat.beq j 0 = true :=
      fun h => let ⟨j, hj, e⟩ := h0 h; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift1 : ∀ q ∈ (splitHints t hs).2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = true ∧ t.seps.get? (j - 1) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h1 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift2 : ∀ c ∈ (splitHints t hs).2.2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = true ∧ t.cuts.get? (j - 1 - t.ns) = some c :=
      fun c hc => let ⟨j, hj, e⟩ := h2 c hc; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift3 : ∀ q ∈ (splitHints t hs).2.2.2, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = false ∧ t.kws.get? (j - 1 - t.ns - t.nc) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h3 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    unfold splitHints
    cases hi0 : Nat.beq i 0
    · simp only [Bool.cond_false]
      cases hi1 : Nat.blt (i - 1) t.ns
      · simp only [Bool.cond_false]
        cases hi2 : Nat.blt (i - 1 - t.ns) t.nc
        · simp only [Bool.cond_false]
          cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some q0 =>
            refine ⟨lift0, lift1, lift2, fun q hq => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hq
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift3 q hq
        · simp only [Bool.cond_true]
          cases hg : t.cuts.get? (i - 1 - t.ns) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some c0 =>
            refine ⟨lift0, lift1, fun c hc => ?_, lift3⟩
            rcases List.mem_cons.mp hc with rfl | hc
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift2 c hc
      · simp only [Bool.cond_true]
        cases hg : t.seps.get? (i - 1) with
        | none => exact ⟨lift0, lift1, lift2, lift3⟩
        | some q0 =>
          refine ⟨lift0, fun q hq => ?_, lift2, lift3⟩
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨i, List.mem_cons_self .., hi0, hi1, hg⟩
          · exact lift1 q hq
    · simp only [Bool.cond_true]
      exact ⟨fun _ => ⟨i, List.mem_cons_self .., hi0⟩, lift1, lift2, lift3⟩
abbrev SepS := (Nat × Nat) × List Nat
abbrev CutS := Nat × Nat × Nat × List Nat × List Nat × Nat
abbrev SepP := (Nat × Nat) × Bool × Bool
abbrev CutP0 := Nat × Nat × Nat × List Nat × Nat × Nat × Bool × Bool
def mkSepsS (u : Bool) (s : List Nat) (ss : List (Nat × Nat)) : List SepS :=
  ss.filterMap fun q => match bad2 (same u q) s with | some bs => some (q, bs) | none => none
def mkCutsS (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      bif Nat.blt (Nat.add k pr) (Nat.add L sLen1) then
        match bad2 (av u d P) s with | some bs => some (d, L, pr, P, bs, sumc d s) | none => none
      else none
def mkSepsP (a b : Nat) (sepsS : List SepS) : List SepP :=
  sepsS.filterMap fun q => bif allIn2 a b q.2 then some (q.1, !(mem1 a q.2), !(mem1 b q.2)) else none
def mkCutsP (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      bif allIn2 a b bs then some (d, Nat.add k pr, Nat.add L tot, P, cn d a, cn d b, !(mem1 a bs), !(mem1 b bs)) else none
def mkSepsZ (u : Bool) (z : Nat) (sepsP : List SepP) : List (Bool × Bool) :=
  sepsP.filterMap fun q => bif same u q.1 z then some q.2 else none
def mkCutsZ (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      let ltz := Nat.add lt (cn d z)
      bif Nat.blt kp ltz then
        let avz := av u d P z
        bif avz || (ava && avb) then some (kp, ltz, ca, cb, ava, avb, avz) else none
      else none
def pairOKF (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsP k a b cutsS
  (opsOf u).all fun o =>
    let z := nb o a b
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      let sepsZ := mkSepsZ u z sepsP
      sepsZ.any (fun q => q.1 && q.2) ||
        let remK := keeps.filter fun kk =>
          !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
            sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
        remK.isEmpty ||
          let cutsZ := mkCutsZ u z cutsP
          remK.all fun kk =>
            cutsZ.any (fun c => match c with
              | (kp, ltz, ca, cb, ava, avb, avz) =>
                (!kk.1 || ava) && (!kk.2 || avb) &&
                Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                  (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
            (un && (let kid := kidN rest a b z kk.1 kk.2; (next.get (h6 kid)).any (fun q => beqL kid q.1))) ||
            (!u && !kws.isEmpty && (let kid := kidN rest a b z kk.1 kk.2; Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid)))
def stOKF (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKF u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsS u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem pairs_perm : ∀ (l : List Nat), ∀ q ∈ pairs l, (q.1 :: q.2.1 :: q.2.2).Perm l
  | [], _, hq => by cases hq
  | x :: xs, q, hq => by
    simp only [pairs, List.mem_append, List.mem_map] at hq
    rcases hq with ⟨⟨y, r⟩, hy, rfl⟩ | ⟨⟨a, b, r⟩, hab, rfl⟩
    · have hp1 : ∀ (m : List Nat), ∀ pr ∈ picks m, (pr.1 :: pr.2).Perm m := by
        intro m; induction m with
        | nil => intro pr hpr; cases hpr
        | cons z zs ihz =>
          intro pr hpr; simp only [picks, List.mem_cons, List.mem_map] at hpr
          rcases hpr with rfl | ⟨⟨w, rw_⟩, hw, rfl⟩
          · exact List.Perm.refl _
          · exact (List.Perm.swap _ _ _).trans ((ihz _ hw).cons z)
      exact (hp1 xs _ hy).cons x
    · have h1 := (pairs_perm xs (a, b, r) hab).cons x
      exact ((List.Perm.swap x b r).cons a).trans ((List.Perm.swap x a (b :: r)).trans h1)
theorem stOKF_sound {u T t k next st} (h : stOKF u T t k next st = true) :
    stOK u T t k next st = true := by
  unfold stOKF at h; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨ha, hT⟩, hpairs⟩ := h
  unfold stOK; simp only [Bool.and_eq_true, ha, hT, true_and]
  obtain ⟨nd, _⟩ := asc_nodup ha
  obtain ⟨hsh0, hsh1, hsh2, hsh3⟩ := splitHints_ok (t := t) (hs := st.2)
  rw [List.all_eq_true]; intro p hp
  have hpf := List.all_eq_true.mp hpairs p hp
  have hperm : (p.1 :: p.2.1 :: p.2.2).Perm st.1 := pairs_perm st.1 p hp
  have hndp : (p.1 :: p.2.1 :: p.2.2).Nodup := hperm.nodup_iff.mpr nd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hndp
  have hlen : p.2.2.length + 2 = st.1.length := by have := hperm.length_eq; simp at this; omega
  unfold pairOK; unfold pairOKF at hpf; rw [List.all_eq_true] at hpf ⊢
  intro o ho; have hfo := hpf o ho; simp only [Bool.or_eq_true] at hfo ⊢
  rcases hfo with ((hz | h0) | hf) | hrest
  · exact Or.inl (Or.inl (Or.inl hz))
  · exact Or.inl (Or.inl (Or.inr h0))
  · exact Or.inl (Or.inr hf)
  · right; rw [List.all_eq_true]; intro kk hkk; simp only [kidOK, Bool.or_eq_true]
    cases hbud : Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2)))
    · right
      let sepsZ := mkSepsZ u (nb o p.1 p.2.1) (mkSepsP p.1 p.2.1 (mkSepsS u st.1 (splitHints t st.2).2.1))
      have sep_hit : ∀ qr ∈ sepsZ, (!kk.1 || qr.1) && (!kk.2 || qr.2) = true →
          st.2.any (hintOK u k next t p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) kk.1 kk.2) = true := by
        intro qr hqr hqok
        simp only [sepsZ, mkSepsZ, mkSepsP, mkSepsS, List.mem_filterMap] at hqr
        obtain ⟨⟨q0, sa, sb⟩, ⟨⟨q1, bs⟩, ⟨q2, hq2, hbad⟩, hall⟩, hsz⟩ := hqr
        cases hbd : bad2 (same u q2) st.1 with
        | none => rw [hbd] at hbad; cases hbad
        | some bs' =>
          rw [hbd] at hbad; cases hbad
          cases ha2 : allIn2 p.1 p.2.1 bs with
          | false => rw [ha2, Bool.cond_false] at hall; cases hall
          | true =>
            rw [ha2, Bool.cond_true] at hall; cases hall
            cases hsz' : same u q1 (nb o p.1 p.2.1) with
            | false => rw [hsz', Bool.cond_false] at hsz; cases hsz
            | true =>
              rw [hsz', Bool.cond_true] at hsz; cases hsz
              obtain ⟨i, hi, hi0, hi1, hg⟩ := hsh1 q1 hq2
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_true, hg, sepEval, hsz', true_and, Bool.and_eq_true]
              simp only [Bool.and_eq_true] at hqok
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · cases hkk1 : kk.1
                · rfl
                · rw [hkk1] at hqok
                  have h1 : !(mem1 p.1 bs) = true := by simpa using hqok.1
                  simpa using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
              · cases hkk2 : kk.2
                · rfl
                · rw [hkk2] at hqok
                  have h2 : !(mem1 p.2.1 bs) = true := by simpa using hqok.2
                  simpa using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
              · rw [List.all_eq_true]; intro x hx
                apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                · exact hndp.1.2 hx
                · exact hndp.2.1 hx
      rcases hrest with hsepsAll | hrest
      · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hsepsAll
        simp only [Bool.and_eq_true] at hqok
        exact sep_hit qr hqr (by simp [hqok.1, hqok.2])
      · cases hseps1 : sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2))
        · have hmemRem : kk ∈ keeps.filter (fun kk =>
              !(Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2))) ||
                sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))) := by
            rw [List.mem_filter]; refine ⟨hkk, ?_⟩; simp only [hbud, Bool.false_or, hseps1, Bool.not_false]
          rcases hrest with hempty | hallRem
          · rw [List.isEmpty_iff] at hempty; rw [hempty] at hmemRem; cases hmemRem
          · have hkk_ok := List.all_eq_true.mp hallRem kk hmemRem
            simp only [Bool.or_eq_true] at hkk_ok
            rcases hkk_ok with (hcut | hnext) | hkw
            · obtain ⟨cz, hcz, hczok⟩ := List.any_eq_true.mp hcut
              simp only [mkCutsZ, mkCutsP, mkCutsS, List.mem_filterMap] at hcz
              obtain ⟨⟨d, kp, lt, P, ca, cb, ava, avb⟩, ⟨⟨d1, L, pr, P1, bs, tot⟩, ⟨⟨d2, L2, pr2, P2⟩, hc2, hbad⟩, hall⟩, hczm⟩ := hcz
              cases hlt0 : Nat.blt (Nat.add k pr2) (Nat.add L2 (Nat.add st.1.length 1)) with
              | false => rw [hlt0, Bool.cond_false] at hbad; cases hbad
              | true =>
                rw [hlt0, Bool.cond_true] at hbad
                cases hbd : bad2 (av u d2 P2) st.1 with
                | none => rw [hbd] at hbad; cases hbad
                | some bs' =>
                  rw [hbd] at hbad; cases hbad
                  cases ha2 : allIn2 p.1 p.2.1 bs with
                  | false => rw [ha2, Bool.cond_false] at hall; cases hall
                  | true =>
                    rw [ha2, Bool.cond_true] at hall; cases hall
                    cases hlt1 : Nat.blt (Nat.add k pr2) (Nat.add (Nat.add L2 (sumc d2 st.1)) (cn d2 (nb o p.1 p.2.1))) with
                    | false => rw [hlt1, Bool.cond_false] at hczm; cases hczm
                    | true =>
                      rw [hlt1, Bool.cond_true] at hczm
                      cases hav0 : av u d2 P2 (nb o p.1 p.2.1) || (!(mem1 p.1 bs) && !(mem1 p.2.1 bs)) with
                      | false => rw [hav0, Bool.cond_false] at hczm; cases hczm
                      | true =>
                        rw [hav0, Bool.cond_true] at hczm; cases hczm
                        obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh2 (d2, L2, pr2, P2) hc2
                        rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
                        simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_true, hg, cutEval, Bool.and_eq_true]
                        have hsum : sumc d2 st.1 = cn d2 p.1 + cn d2 p.2.1 + sumc d2 p.2.2 := by
                          rw [←sumc_perm hperm]; simp only [sumc, Nat.add_eq]; omega
                        have hrest_av : p.2.2.all (av u d2 P2) = true := by
                          rw [List.all_eq_true]; intro x hx
                          apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                          intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                          · exact hndp.1.2 hx
                          · exact hndp.2.1 hx
                        simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.add_eq] at hczok hlt0
                        have hka : keepB u d2 P2 kk.1 p.1 = true := by
                          cases hkk1 : kk.1
                          · rfl
                          · rw [hkk1] at hczok
                            have h1 : !(mem1 p.1 bs) = true := by simpa using hczok.1.1
                            simpa [keepB] using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
                        have hkb : keepB u d2 P2 kk.2 p.2.1 = true := by
                          cases hkk2 : kk.2
                          · rfl
                          · rw [hkk2] at hczok
                            have h2 : !(mem1 p.2.1 bs) = true := by simpa using hczok.1.2
                            simpa [keepB] using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
                        have hsc : (bif av u d2 P2 (nb o p.1 p.2.1) then k + pr2 else k + pr2 + 1) <
                            L2 + ((sumc d2 p.2.2 + cn d2 (nb o p.1 p.2.1)) + (keepC d2 kk.1 p.1 + keepC d2 kk.2 p.2.1)) := by
                          have h1 := hczok.2
                          cases hkk1 : kk.1 <;> cases hkk2 : kk.2 <;> simp only [hkk1, hkk2, keepC, Bool.cond_true, Bool.cond_false] at h1 ⊢ <;> omega
                        refine ⟨?_, ⟨⟨⟨⟨?_, ?_⟩, hka⟩, hkb⟩, hrest_av⟩⟩
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]; omega
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]
                          cases havz : av u d2 P2 (nb o p.1 p.2.1) <;> simp only [havz, Bool.cond_true, Bool.cond_false] at hsc <;> omega
                        · cases havz : av u d2 P2 (nb o p.1 p.2.1)
                          · rw [havz, Bool.false_or, Bool.and_eq_true] at hav0
                            simp only [havz, Bool.cond_false, Bool.and_eq_true, Nat.blt_eq, Nat.add_eq] at hsc ⊢
                            exact ⟨⟨hsc, bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.1)⟩,
                              bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.2)⟩
                          · rfl
            · simp only [Bool.and_eq_true] at hnext
              obtain ⟨i, hi, hi0⟩ := hsh0 hnext.1
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_true]; exact hnext.2
            · simp only [Bool.and_eq_true] at hkw
              obtain ⟨q, hq, hqok⟩ := List.any_eq_true.mp hkw.2.2
              obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh3 q hq
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_false, hg, Bool.and_eq_true]
              exact ⟨⟨hkw.1.1, hkw.2.1⟩, hqok⟩
        · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hseps1
          exact sep_hit qr hqr hqok
    · exact Or.inl (by simpa [Nat.add_zero] using hbud)
def stOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (p : StP) : Bool :=
  stOKF u T t k next p
def levelOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (D : List StP) : Bool :=
  D.all (stOKP u T t k next)
theorem levelLeaf {u R T E t k next xs} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelNT u T k next) (h : levelOKP u T t k next xs = true) :
    LevelNT u T (k+1) (.leaf xs) := by
  intro _ p hp
  exact stStep hB ht hI (stOKF_sound (List.all_eq_true.mp h p hp))
theorem levelEmpty {u T k} : LevelNT u T k (.leaf []) := by
  intro _ _ hp; cases hp
theorem levelNode {u T k l r} (hl : LevelNT u T k l) (hr : LevelNT u T k r) :
    LevelNT u T k (.node l r) := by
  intro b p hp
  unfold BTree.get at hp
  cases hb : Nat.beq (Nat.land b 1) 0
  · rw [hb, Bool.cond_false] at hp; exact hr _ p hp
  · rw [hb, Bool.cond_true] at hp; exact hl _ p hp
theorem levelLeafChunks {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelNT u T k next) (cs : List (List StP))
    (h : ∀ c ∈ cs, levelOKP u T t k next c = true) :
    LevelNT u T (k+1) (.leaf cs.flatten) := by
  intro _ p hp
  obtain ⟨c, hc, hp⟩ := List.mem_flatten.mp hp
  exact stStep hB ht hI (stOKF_sound (List.all_eq_true.mp (h c hc) p hp))
theorem lowSearchT {u R T E K D} (hB : baseOK T R E = true) (hI : LevelNT u T K D)
    (b : Nat) (h : (D.get b).any (fun p => beqL (R.map xN) (p.1)) = true) : LowN u R T (K+1) := by
  apply lowOf hB
  obtain ⟨q, hq, e⟩ := List.any_eq_true.mp h
  have := hI b q hq
  rw [←beqL_ok e] at this
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def wiresLe (r s : Row) (w : List Sig) : Prop :=
  ∀ i, bit r (w.getD i zero) = true → bit s (w.getD i zero) = true
theorem mono_step {r s : Row} {w : List Sig} {g : Gate}
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (w ++ [gv w g]) := by
  have hv : bit r (gv w g) = true → bit s (gv w g) = true := by
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · clear hnot
      induction l with
      | nil => simp [gv, bit_one]
      | cons a l ih =>
        change bit r (prime false _ _) = true → bit s (prime false _ _) = true
        simp only [bit_prime, Bool.false_eq_true, ite_false, Bool.and_eq_true]
        exact fun ⟨h1, h2⟩ => ⟨hle a h1, ih h2⟩
    · clear hnot
      induction l with
      | nil => simp [gv, bit_zero]
      | cons a l ih =>
        change bit r (prime true _ _) = true → bit s (prime true _ _) = true
        simp only [bit_prime, ite_true, Bool.or_eq_true]
        exact fun h => h.elim (fun h1 => Or.inl (hle a h1)) (fun h2 => Or.inr (ih h2))
    · simp [isNot] at hnot
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hv
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem mono_exec {r s : Row} (gs : List Gate) (w : List Sig)
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : ∀ g ∈ gs, isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (execute gs w) := by
  induction gs generalizing w with
  | nil => exact hle
  | cons g gs ih =>
    exact ih (w ++ [gv w g])
      (fun a ha => hleg a (by simp [ha]))
      (fun a ha => hnot a (by simp [ha]))
      (mono_step (hleg g (by simp)) (hnot g (by simp)) hle)
theorem execute_append (gs1 gs2 : List Gate) (w : List Sig) :
    execute (gs1 ++ gs2) w = execute gs2 (execute gs1 w) :=
  List.foldl_append ..
theorem split_one_not (gs : List Gate) (h1 : gs.countP isNot = 1) :
    ∃ gs1 g gs2, gs = gs1 ++ g :: gs2 ∧ isNot g = true ∧
      (∀ x ∈ gs1, isNot x = false) ∧ (∀ x ∈ gs2, isNot x = false) := by
  induction gs with
  | nil => simp at h1
  | cons x xs ih =>
    rw [List.countP_cons] at h1
    cases hx : isNot x
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1
      obtain ⟨gs1, g, gs2, rfl, hg, h1', h2'⟩ := ih h1
      exact ⟨x :: gs1, g, gs2, rfl, hg, fun a ha => by rcases List.mem_cons.mp ha with rfl | ha; exact hx; exact h1' a ha, h2'⟩
    · simp only [hx, ↓reduceIte] at h1
      have h0 : xs.countP isNot = 0 := by omega
      have hall : ∀ y ∈ xs, isNot y = false := by
        intro y hy
        cases hy' : isNot y
        · rfl
        · have : 0 < xs.countP isNot := List.countP_pos_iff.mpr ⟨y, hy, hy'⟩
          omega
      exact ⟨[], x, xs, rfl, hx, by simp, hall⟩
theorem wiresLe_append_not {r s : Row} {w : List Sig} {h : Sig}
    (hle : wiresLe r s w) (hn : bit r (neg h) = true → bit s (neg h) = true) :
    wiresLe r s (w ++ [neg h]) := by
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hn
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem one_not_collapse {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (h1 : gs.countP isNot = 1)
    (h0r : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w0)
    (hr1 : ∀ r : Row, wiresLe r ⟨127, by omega⟩ w0)
    (hT0 : bit ⟨0, by omega⟩ T = true) (hT1 : bit ⟨127, by omega⟩ T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    ∃ gs1, gs1.length < gs.length ∧
      (∀ g ∈ gs1, g ∈ gs) ∧
      (∀ g ∈ gs1, isNot g = false) ∧
      (∃ i, (execute gs1 w0).getD i zero = neg T) := by
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hw2 : execute (gs1 ++ g :: gs2) w0 = execute gs2 (w1 ++ [neg h]) := by
    rw [execute_append]
    change execute gs2 (w1 ++ [gv w1 g]) = _
    rw [hgv]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := hw2 ▸ hout
  have h0w1 : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (h0r r)
  have hrw1 : ∀ r : Row, wiresLe r ⟨127, by omega⟩ w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (hr1 r)
  have h_eq : h = neg T := by
    have h01_ne : bit ⟨0, by omega⟩ h ≠ bit ⟨127, by omega⟩ h := by
      intro heq
      have hle_all : wiresLe ⟨0, by omega⟩ ⟨127, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 ⟨127, by omega⟩) (by rw [bit_neg, bit_neg, heq]; exact id)
      have hfinal := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_all outIdx
      rw [hout2, hT0, hT1] at hfinal
      exact Bool.noConfusion (hfinal rfl)
    have hle_h : bit ⟨0, by omega⟩ h = true → bit ⟨127, by omega⟩ h = true := by
      cases hi : g.inputs with
      | nil => simp [h, hi, bit_zero]
      | cons idx _ =>
        simp only [h, hi, List.map_cons, List.headD_cons]
        exact h0w1 ⟨127, by omega⟩ idx
    have hh0 : bit ⟨0, by omega⟩ h = false := by
      cases hb : bit ⟨0, by omega⟩ h
      · rfl
      · exact False.elim (h01_ne (hb.trans (hle_h hb).symm))
    have hh1 : bit ⟨127, by omega⟩ h = true := by
      cases hb : bit ⟨127, by omega⟩ h
      · exact False.elim (h01_ne (hh0.trans hb.symm))
      · rfl
    apply bit_ext
    intro r
    rw [bit_neg]
    cases hbr : bit r h
    · have hle_r : wiresLe ⟨0, by omega⟩ r (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 r) (by rw [bit_neg, bit_neg, hh0, hbr]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT0] at hfin
      rw [hfin rfl]; rfl
    · have hle_r : wiresLe r ⟨127, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (hrw1 r) (by rw [bit_neg, bit_neg, hbr, hh1]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT1] at hfin
      cases htr : bit r T
      · rfl
      · exact Bool.noConfusion (hfin htr)
  refine ⟨gs1, by simp, fun x hx => by simp [hx], h1not, ?_⟩
  cases hi : g.inputs with
  | nil =>
    have : h = zero := by simp [h, hi]
    rw [this] at h_eq
    have := congrArg (bit ⟨127, by omega⟩) h_eq
    rw [bit_zero, bit_neg, hT1] at this
    exact Bool.noConfusion this
  | cons idx _ =>
    refine ⟨idx, ?_⟩
    simpa [h, hi, w1] using h_eq
abbrev RE {α : Type} : RTree α := RTree.empty
abbrev RL {α : Type} := @RTree.leaf α
abbrev RN {α : Type} := @RTree.node α
abbrev BL {α : Type} := @BTree.leaf α
abbrev BN {α : Type} := @BTree.node α
abbrev LL {u R T E t k next xs} := @levelLeaf u R T E t k next xs
abbrev LN {u T k l r} := @levelNode u T k l r
abbrev K := levelOKP
def w0:=0xcccccccccccccccccccccccccccccccc
def w1:=0xffff0000ffff0000ffff0000ffff0000
def w2:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w3:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w4:=0xffffffff00000000ffffffff00000000
def w5:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w6:=0xffffffffffffffff0000000000000000
def w7:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w8:=0xffffffffffffffffffffffff00000000
def w9:=0xffffffffffff0000ffffffffffff0000
def w10:=0xffffff00ffffff00ffffff00ffffff00
def w11:=0xffffffffffffffffffff0000ffff0000
def w12:=0xeeee0000eeee0000eeee0000eeee0000
def w13:=0xfffffffff0f0f0f0fffffffff0f0f0f0
def w14:=0xffccffccffccffccffccffccffccffcc
def w15:=0xffffffffffffffffaaaaaaaaaaaaaaaa
def w16:=0xffffffffffffffffff00ff00ff00ff00
def w17:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w18:=0xffffffffffff0000ffffffff00000000
def w19:=0xffffff00ffffff00ff00ff00ff00ff00
def w20:=0xffffffffccccccccffffffffcccccccc
def w21:=0xfafafafafafafafafafafafafafafafa
def w22:=0xffff0000ffff00000000000000000000
def w23:=0xf0f0f0f0f0f0f0f0f0f00000f0f00000
def w24:=0xffffffffffffffffeeee0000eeee0000
def w25:=0xffffffffffff0000ffff0000ffff0000
def w26:=0xffffffffff00ff00ffffffffff00ff00
def w27:=0xffff0000ffff0000aaaa0000aaaa0000
def w28:=0xff000000ff000000ff000000ff000000
def w29:=0xffffccccffffccccffffccccffffcccc
def w30:=0xaaaa0000aaaa0000aaaa0000aaaa0000
def w31:=0xff00ff00ff00ff00ff00ff00000000
def w32:=0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0
def w33:=0xffffffffffffffffffffffffffff0000
def w34:=0xffffffffffffff00ffffffff00000000
def w35:=0x88888888888888888888888888888888
def w36:=0xffffffff000000000000000000000000
def w37:=0xffffffffffffff00ff00ff00ff00ff00
def w38:=0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
def w39:=0xffffffffff00ff00ff00ff00ff00ff00
def w40:=0xffffffffffff00000000000000000000
def w41:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
def w42:=0x22222222222222222222222222222222
def w43:=0xf000f000f000f000f000f000f000f000
def w44:=0xf0f00000f0f00000f0f00000f0f00000
def w45:=0xffffccccffffcccccccccccccccccccc
def w46:=0xffffccccffffcccceeeecccceeeecccc
def w47:=0xffffffffffffffffffffff00ffffff00
def w48:=0xcccccccccccccccccccc0000cccc0000
def w49:=0xeeeeeeeee0e0e0e0eeeeeeeee0e0e0e0
def w50:=0xff00ff00ff00ff00ff00ff0000000000
def w51:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w52:=0xffffff00ffffff000000000000000000
def w53:=0xf0f0f0f0f0f0f0f00000000000000000
def w54:=0xfaaafaaafaaafaaafaaafaaafaaafaaa
def w55:=0xffff0000ffff0000ffff000000000000
def w56:=0x44444444444444444444444444444444
def w57:=0xffccccccffccccccffccccccffcccccc
def w58:=0xffeeff00ffeeff00ffeeff00ffeeff00
def w59:=0xffffffffffffff00ffffffffffffff00
def w60:=0xffff0000ffff0000000000000000
def w61:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w62:=0xfffffffff0f0f0f0ffff0000f0f00000
def w63:=0xf000f000f000f000f000f000f000f0
def w64:=0xff00ff00ffffff00ff00ff00ffffff00
def w65:=0xfffffffff000f000fffffffff000f000
def w66:=0xfffffffff0f0c0c0fffffffff0f0c0c0
def w67:=0xffffffffffff0000aaaaaaaaaaaa0000
def w68:=0xffff0000ffff0000
def w69:=0xffffffff00000000ffff0000
def w70:=0xee00ee00ee00ee00ee00ee00ee00ee
def w71:=0xfc00fc00fc00fc00fc00fc00fc00fc
def w72:=0x33330000333300003333000033330000
def w73:=0xeeeeeeeeeeee0000eeeeeeeeeeee0000
def w74:=0xeeeeeeeeeeeeeeeeeeee0000eeee0000
def w75:=0xfffff0f0fffff0f0f0f0f0f0f0f0f0f0
def w76:=0xffffff00ffffff00ffaaff00ffaaff00
def w77:=0xfffffffff0f0f0f0ffffffff00000000
def w78:=0xffffffffffffffffcccccccccccccccc
def w79:=0xfa00fa00fa00fa00fa00fa00fa00fa
def w80:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w81:=0xeeeeee00eeeeee00eeeeee00eeeeee00
def w82:=0xffccffccffccffcc0000000000000000
def w83:=0xffffaaaaffffaaaaaaaaaaaaaaaaaaaa
def w84:=0xffffaaaaffffaaaaffffaaaaffffaaaa
def w85:=0xfffff0f0fffff0f0fffff0f0fffff0f0
def w86:=0xffffff00ffffff00aaaaaa00aaaaaa00
def w87:=0xffffffff00000000ffffff0000000000
def w88:=0xffffffffaaaaaaaaffffffffaaaaaaaa
def w89:=0xffffffffcccccccc0000000000000000
def w90:=0xfffffffff0f0f0f0fffffffff0f00000
def w91:=0xeeee0000eeee0000eeee0000eeee
def w92:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w93:=0xff00ff000000ff00ff00ff00000000
def w94:=0xf0f0f0f0f0f0f0f0f0f0f000f0f0f000
def w95:=0xfa00fa00fa00fa00fa00fa00fa00fa00
def w96:=0xff88ff88ff88ff88ff88ff88ff88ff88
def w97:=0xffffffff0000ffffffffffff00000000
def w98:=0xffffffffeeee0000ffffffffeeee0000
def w99:=0xffffffffffffffffffffffffff00ff00
def w100:=0xf0f0f0f000000000f0f0f0f0
def w101:=0xffff0000ffff0000ffff00000000
def w102:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a
def w103:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
def w104:=0x30303030303030303030303030303030
def w105:=0xeeeecccceeeecccceeeecccceeeecccc
def w106:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f00000
def w107:=0xfefefefefefefefefefefefefefefefe
def w108:=0xffff000000000000ffff000000000000
def w109:=0xfffff0f0fffff0f0ffff0000ffff0000
def w110:=0xffffff00ffffff00ffffff0000000000
def w111:=0xffffffccffffffcccccccccccccccccc
def w112:=0xffffffccffffffccffffffccffffffcc
def w113:=0xfffffffff0f00000fffffffff0f00000
def w114:=0xffffffffffccffccffffffff00000000
def w115:=0xffffffffffffcccccccccccccccccccc
def w116:=0xffffffffffffccccffffffffffffcccc
def w117:=0xffffffffffffff00ffffffffff00ff00
def w118:=0xfffffffffffffffff0f00000f0f00000
def w119:=0xffffffffffffffffffff000000000000
def w120:=0xffff0000
def w121:=0xffffffff0000000000000000
def w122:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w123:=0x54545454545454545454545454545454
def w124:=0x55445544554455445544554455445544
def w125:=0x77007700770077007700770077007700
def w126:=0xaa88aa88aa88aa88aa88aa88aa88aa88
def w127:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w128:=0xcececececececececececececececece
def w129:=0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w130:=0xecececececececececececececececec
def w131:=0xee00ee00ee00ee00ee00ee00ee00ee00
def w132:=0xf0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0
def w133:=0xf0f0f0f000000000f0f0f0f000000000
def w134:=0xf0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0
def w135:=0xfaf8faf8faf8faf8faf8faf8faf8faf8
def w136:=0xffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
def w137:=0xfff0fff0fff0fff0ff00ff00ff00ff00
def w138:=0xffff8888ffff8888ffff8888ffff8888
def w139:=0xfffffff0fffffff0f0f0f0f0f0f0f0f0
def w140:=0xffffffff00000000ffff000000000000
def w141:=0xffffffffa0a0a0a0ffffffffa0a0a0a0
def w142:=0xffffffffffff0000ffffffffaaaa0000
def w143:=0xfffffffffffff0f0f0f0f0f0f0f0f0f0
def w144:=0xffff000000000000ffff0000
def w145:=0xaaaa0000aaaa0000aaaa0000aaaa
def w146:=0x220022002200220022002200220022
def w147:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w148:=0xf200f200f200f200f200f200f200f2
def w149:=0xf400f400f400f400f400f400f400f4
def w150:=0xfe00fe00fe00fe00fe00fe00fe00fe
def w151:=0xff00ff00ff00ff00ff00ff00ff0000
def w152:=0xf0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e
def w153:=0x32323232323232323232323232323232
def w154:=0x33332222333322223333222233332222
def w155:=0x33333333333333333333000033330000
def w156:=0x66666666666666666666666666666666
def w157:=0x70707070707070707070707070707070
def w158:=0x77770000777700007777000077770000
def w159:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w160:=0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def w161:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w162:=0xcccccccccccccccccccccc00cccccc00
def w163:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w164:=0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
def w165:=0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w166:=0xf4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4
def w167:=0xfac8fac8fac8fac8fac8fac8fac8fac8
def w168:=0xff44ff44ff44ff44ff44ff44ff44ff44
def w169:=0xffeeffeeffeeffeeffeeffeeffeeffee
def w170:=0xfff0ff00fff0ff00fff0ff00fff0ff00
def w171:=0xfffcfffcfffcfffcfffcfffcfffcfffc
def w172:=0xffff0000ffff0000cccc0000cccc0000
def w173:=0xffff0000ffff0000ff000000ff000000
def w174:=0xffffccccf0f0c0c0ffffccccf0f0c0c0
def w175:=0xffffccccffffcccc0000000000000000
def w176:=0xfffff0f0ffff0000fffff0f0ffff0000
def w177:=0xffffff00ffffff00ffccff00ffccff00
def w178:=0xffffffaaffffffaaaaaaaaaaaaaaaaaa
def w179:=0xffffffccffffffcceeeeeecceeeeeecc
def w180:=0xffffffccffffffccff00ff00ff00ff00
def w181:=0xffffffccffffffccffff0000ffff0000
def w182:=0xffffffff88888888ffffffff88888888
def w183:=0xffffffffcccccccccccccccccccccccc
def w184:=0xffffffffccccccccff00ff00cc00cc00
def w185:=0xffffffffccccccccffff0000cccc0000
def w186:=0xffffffffffccffccff00ff00ff00ff00
def w187:=0xffffffffffffaaaaaaaaaaaaaaaaaaaa
def w188:=0xffffffffffffcccceeeeeeeeeeeecccc
def w189:=0xffffffffffffccccffff0000ffff0000
def w190:=0xffffffffffffccccffffffff00000000
def w191:=0xfffffffffffff0f0fffffffff0f0f0f0
def w192:=0xfffffffffffffffff0f0f0f000000000
def w193:=0xff00ff00ffffff00
def w194:=0xffffffffffff0000
def w195:=0xffff0000000000000000
def w196:=0xff00ff0000000000000000
def w197:=0xf0f0f0f000000000f0f00000
def w198:=0xffffff0000000000ff00ff00
def w199:=0xffffffff00000000ffffff00
def w200:=0xaa000000aa000000aa000000aa
def w201:=0xff000000ff000000ff00000000
def w202:=0xa0a00000a0a00000a0a00000a0a
def w203:=0xccee0000ccee0000ccee0000ccee
def w204:=0xcece0000cece0000cece0000cece
def w205:=0xfafa0000fafa0000fafa0000fafa
def w206:=0xfefe0000fefe0000fefe0000fefe
def w207:=0xffaa0000ffaa0000ffaa0000ffaa
def w208:=0xffee0000ffee0000ffee0000ffee
def w209:=0xffff0000ffff0000ffffffff0000
def w210:=0xffff0000ffffffff0000ffff0000
def w211:=0xe000e000e000e000e000e000e000e
def w212:=0x320032003200320032003200320032
def w213:=0xf000fa00f000fa00f000fa00f000fa
def w214:=0xff000000ff000000ff000000000000
def w215:=0xff00aa00ff00aa00ff00aa00ff00aa
def w216:=0xff00fa00ff00fa00ff00fa00ff00fa
def w217:=0xff00ff000000ff0000000000000000
def w218:=0x2020202020202020202020202020202
def w219:=0x7000700070007000700070007000700
def w220:=0xe000e000e000e000e000e000e000e00
def w221:=0xf000f0a0f000f0a0f000f0a0f000f0a
def w222:=0xf020f020f020f020f020f020f020f02
def w223:=0xf0f00000f0f00000f0f00000f0f0000
def w224:=0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a
def w225:=0xf0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a
def w226:=0x33223322332233223322332233223322
def w227:=0x33303330333033303330333033303330
def w228:=0x33330022333300223333002233330022
def w229:=0x33330202333302023333020233330202
def w230:=0x33333232333332323333323233333232
def w231:=0x33333322333333223333332233333322
def w232:=0x50505050505050505050505050505050
def w233:=0x55555050555550505555505055555050
def w234:=0x55555500555555005555550055555500
def w235:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w236:=0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0
def w237:=0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00
def w238:=0xaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0
def w239:=0xccccccccc0c0c0c0cccc0000c0c00000
def w240:=0xcccccccccccccccccccccccccccc0000
def w241:=0xcceecceecceecceecceecceecceeccee
def w242:=0xccfcccfcccfcccfcccfcccfcccfcccfc
def w243:=0xccfeccfeccfeccfeccfeccfeccfeccfe
def w244:=0xeecceecceecceecceecceecceecceecc
def w245:=0xeeeeececeeeeececeeeeececeeeeecec
def w246:=0xeeeeeecceeeeeecceeeeeecceeeeeecc
def w247:=0xeeeeeeee00000000eeeeeeee00000000
def w248:=0xeeeeeeeee0e0c0c0eeeeeeeee0e0c0c0
def w249:=0xeeeeeeeeececececeeeeeeeeecececec
def w250:=0xeeeeeeeeeeee0000eeee0000eeee0000
def w251:=0xf0f0f000f0f0f000f0f0f000f0f0f000
def w252:=0xf0f0f0f0f0f00000f0f00000f0f00000
def w253:=0xf0f0f0f0f0f00000f0f0f0f0f0f00000
def w254:=0xf0f0f0f0f0f0f0f0e0e00000e0e00000
def w255:=0xf0f0f0f0f0f0f0f0f000f000f000f000
def w256:=0xf0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0
def w257:=0xf0f0f0f0f0f0f0f0f0f0f0f000000000
def w258:=0xf0f0fafaf0f0fafaf0f0fafaf0f0fafa
def w259:=0xf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc
def w260:=0xfafa0000fafa0000fafa0000fafa0000
def w261:=0xfafafaf0fafafaf0fafafaf0fafafaf0
def w262:=0xfc00fc00fc00fc00fc00fc00fc00fc00
def w263:=0xfcccfcccfcccfcccfcccfcccfcccfccc
def w264:=0xff000000ff000000ff000000ffff0000
def w265:=0xff00ff00ff00ff00ff00ff00ff000000
def w266:=0xff00ff00ff00ff00ff00ff00ffffff00
def w267:=0xff00ff00ffffff000000000000000000
def w268:=0xff00ffaaff00ffaaff00ffaaff00ffaa
def w269:=0xff0cff0cff0cff0cff0cff0cff0cff0c
def w270:=0xff22ff22ff22ff22ff22ff22ff22ff22
def w271:=0xff30ff30ff30ff30ff30ff30ff30ff30
def w272:=0xff50ff50ff50ff50ff50ff50ff50ff50
def w273:=0xffa8ffa8ffa8ffa8ffa8ffa8ffa8ffa8
def w274:=0xffaaffa0ffaaffa0ffaaffa0ffaaffa0
def w275:=0xffcc0000ffcc0000ffcc0000ffcc0000
def w276:=0xffeeffccffeeffcceeee0000eeee0000
def w277:=0xfff8fff8fff8fff8fff8fff8fff8fff8
def w278:=0xffff0000cccc0000ffff0000cccc0000
def w279:=0xffff0000ffffffffffff0000ffff0000
def w280:=0xffff00aaffff00aaffff00aaffff00aa
def w281:=0xffff00ffffff00ffffff00ffffff0000
def w282:=0xffff0a0affff0a0affff0a0affff0a0a
def w283:=0xffffa8a8ffffa8a8ffffa8a8ffffa8a8
def w284:=0xffffaa88ffffaa88ffffaa88ffffaa88
def w285:=0xffffccccf0f0c0c0eeeecccce0e0c0c0
def w286:=0xfffffafafffffafafffffafafffffafa
def w287:=0xffffff0000000000ff00ff0000000000
def w288:=0xffffff00cccccc00ffffff00cccccc00
def w289:=0xffffff00ffccff00ffffff00ffccff00
def w290:=0xffffff00ffffff00cccccc00cccccc00
def w291:=0xffffff00ffffff00ffffff00ff00ff00
def w292:=0xffffffaaffffffaaffffffaaffffffaa
def w293:=0xfffffff0fffffff0ffffff00ffffff00
def w294:=0xffffffff00000000ffffffffffff0000
def w295:=0xffffffff0000ffff0000000000000000
def w296:=0xffffffff0000ffffffff000000000000
def w297:=0xffffffff00ff0000ffffffff00000000
def w298:=0xffffffff0f0f0f0fffff00000f0f0000
def w299:=0xffffffffa8a8a8a8ffffffffa8a8a8a8
def w300:=0xffffffffaa00aa00ffffffffaa00aa00
def w301:=0xffffffffeeee0000eeee0000eeee0000
def w302:=0xffffffffeeeecccceeee0000eeee0000
def w303:=0xffffffffeeeeeeeeffffffffeeeeeeee
def w304:=0xfffffffff0f000000000000000000000
def w305:=0xfffffffff0f00000aaaaaaaaa0a00000
def w306:=0xfffffffff0f00000f0f00000f0f00000
def w307:=0xfffffffff0f0f0f0eeee0000e0e00000
def w308:=0xfffffffff0f0f0f0ffffff00f0f0f000
def w309:=0xfffffffffafafafafffffffffafafafa
def w310:=0xfffffffffcfcfcfcfffffffffcfcfcfc
def w311:=0xffffffffffcc0000ffffffffffcc0000
def w312:=0xfffffffffff0ff00ff00ff00ff00ff00
def w313:=0xfffffffffff0ff00fffffffffff0ff00
def w314:=0xfffffffffff0fff0ffffffffff00ff00
def w315:=0xffffffffffff0000aaaa0000aaaa0000
def w316:=0xffffffffffff0000cccccccccccc0000
def w317:=0xffffffffffff0000ff00ff00ff000000
def w318:=0xffffffffffff0000ffffffffcccc0000
def w319:=0xffffffffffff0000ffffffffff000000
def w320:=0xfffffffffffff0f0ffffffffffff0000
def w321:=0xffffffffffffff000000000000000000
def w322:=0xffffffffffffff00aaaaaaaaaaaaaa00
def w323:=0xfffffffffffffff0fffffffff0f0f0f0
def w324:=0xffffffffffffffff00000000ffff0000
def w325:=0xffffffffffffffffeeeeee00eeeeee00
def w326:=0xffffffffffffffffeeeeeeeeeeee0000
def w327:=0xffffffffffffffffff00ff00ffffff00
def w328:=0xffffffffffffffffffcc0000ffcc0000
def w329:=0xffffffffffffffffffccffccffccffcc
def w330:=0xfffffffffffffffffff0ff00fff0ff00
def w331:=0xffffffffffffffffffff0000cccc0000
def w332:=0xffffffffffffffffffffccccffffcccc
def w333:=0xfffffffffffffffffffff0f0ffff0000
def w334:=0xffffffffffffffffffffffffcccccccc
def w335:=0xfffffffffffffffffffffffff0f00000
def w336:=0xffffffffffffffffffffffffffffff00
def s1_T : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,6,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RL (5,4)) (RL (6,2))) (RL (3,2))) (RN (RN (RL (6,4)) (RL (5,1))) (RL (3,1)))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D2 : BTree StP := BL []
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := levelEmpty
noncomputable def s1_G3x0:=[([w5,w0,w2],[1,3,2,4,5,6])]
noncomputable def s1_D3:=(BL s1_G3x0)
set_option maxHeartbeats 0 in theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := rfl
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LL s1_B s1_W s1_I2 s1_C3x0)
theorem s1_L : LowN true s1_R s1_T 4 := lowSearchT s1_B s1_I3 63 (rfl)
def s2_T : Nat := 0xeae8eae8eae8eae8eae8eae8eae8eae8
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,4,[0,1,2])]
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  unfold s2_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s2_B s1_B s1_L rfl,by simp⟩
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s2_t : Tabs := (1,0,s2_C.map (mkCut true s2_Z),RE,RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D3 : BTree StP := BL []
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := levelEmpty
noncomputable def s2_G4x0:=[([w5,w0,w2,w3],[1])]
noncomputable def s2_D4:=(BL s2_G4x0)
set_option maxHeartbeats 0 in theorem s2_C4x0 : K true s2_T s2_t 3 s2_D3 s2_G4x0 = true := rfl
theorem s2_I4 : LevelNT true s2_T 4 s2_D4 := (LL s2_B s2_W s2_I3 s2_C4x0)
theorem s2_L : LowN true s2_R s2_T 5 := lowSearchT s2_B s2_I4 5 (rfl)
def s3_T : Nat := 0xfeeefaa8feeefaa8feeefaa8feeefaa8
def s3_R : List Nat := [0,1,2,3,4]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,5,[0,2,3,1]),(0xff00ff00ff00ff00ff00ff00ff00ff,5,[0,1,4,2]),(0x33333333333333333333333333333333,5,[0,2,3,4]),(0x3333000033330000333300003333,4,[0,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0,1,4,3]),(0xf000f000f000f000f000f000f000f,4,[0,1,4])]
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s3_B s2_B s2_L rfl,mkSlice (w:=0) s3_B s2_B s2_L rfl,mkSlice (w:=0) s3_B s2_B s2_L rfl,mkSlice (w:=0) s3_B s1_B s1_L rfl,mkSlice (w:=0) s3_B s2_B s2_L rfl,mkSlice (w:=0) s3_B s1_B s1_L rfl,by simp⟩
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (3,[])) (RL (1,[]))) (RN (RL (5,[])) (RL (0,[(2,0,3)])))) (RN (RN (RL (4,[])) (RL (0,[]))) (RN (RL (2,[])) (RL (1,[(2,0,3)])))))
def s3_t : Tabs := (8,37,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RN (RN (RN (RL (3,1)) (RL (3,10))) (RL (28,24))) (RN (RL (12,8)) (RL (25,24)))) (RN (RN (RN (RL (17,1)) (RL (12,10))) (RL (26,10))) (RN (RL (18,6)) (RL (3,6))))) (RN (RN (RN (RN (RL (18,2)) (RL (5,20))) (RL (22,6))) (RN (RL (3,2)) (RL (5,6)))) (RN (RN (RL (14,6)) (RL (9,8))) (RN (RL (11,10)) (RL (5,0)))))) (RN (RN (RN (RN (RN (RL (5,1)) (RL (9,24))) (RL (22,20))) (RN (RL (5,4)) (RL (12,20)))) (RN (RN (RL (18,16)) (RL (28,20))) (RN (RL (12,4)) (RL (9,10))))) (RN (RN (RN (RN (RL (9,1)) (RL (12,6))) (RL (26,24))) (RN (RL (18,10)) (RL (17,20)))) (RN (RN (RL (14,10)) (RL (7,6))) (RN (RL (21,20)) (RL (17,24))))))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D3 : BTree StP := BL []
theorem s3_I3 : LevelNT true s3_T 3 s3_D3 := levelEmpty
noncomputable def s3_G4x0:=[([w5,w0,w135,w3,w1],[10,9,14,5,3,24,7,40,32,13,12]),([w229,w5,w2,w3,w1],[10,6,9,4,5,14,3,2,11,13,12,43]),([w216,w5,w0,w2,w1],[10,6,7,5,9,19,2,11,3,1,8,41]),([w213,w5,w0,w2,w1],[14,1,3,9,6,10,2,19,16,8,39]),([w148,w5,w0,w2,w1],[11,6,2,5,10,3,8,1,19,39]),([w5,w0,w261,w3,w1],[10,14,8,1,3,11,33,16,7,6,12,40,41]),([w5,w0,w2,w3,w283],[6,23,16,8,7,4,30,9,1,12,38,39,42]),([w152,w5,w0,w3,w1],[11,1,9,5,4,7,10,3,6,13,12]),([w231,w5,w2,w3,w1],[1,2,4,11,5,8,6,14,15,3,13,12]),([w228,w5,w2,w3,w1],[6,2,14,15,5,9,3,4,11,13,12,43]),([w230,w5,w2,w3,w1],[10,2,4,6,5,7,11,3,9,13,12]),([w5,w0,w2,w3,w284],[10,6,9,25,7,27,2,8,14,1,13,38,39,42])]
noncomputable def s3_G4x1:=[([w222,w5,w0,w3,w1],[10,9,6,5,4,3,7,1,11,21,42]),([w204,w5,w0,w2,w3],[10,1,9,4,11,14,8,6,7]),([w208,w5,w0,w2,w3],[11,1,2,4,6,8,7,10,13,14,43,39]),([w203,w5,w0,w2,w3],[3,2,14,6,9,11,1,7,15,8,41]),([w206,w5,w0,w2,w3],[10,5,1,2,4,8,6,7,9,12,43]),([w150,w5,w0,w2,w1],[10,4,1,2,5,8,3,6,12,11,13,42]),([w225,w5,w0,w3,w1],[2,6,5,8,10,4,19,7,1,12]),([w221,w5,w0,w3,w1],[10,1,9,3,4,6,7,21,16,42])]
noncomputable def s3_G4x2:=[([w5,w0,w2,w273,w1],[6,15,9,14,5,3,23,28,8,40,13,12]),([w5,w0,w2,w274,w1],[6,11,9,25,7,3,1,29,8,13,40,41]),([w5,w245,w2,w3,w1],[6,11,4,3,7,9,24,34,38,13,12]),([w5,w246,w2,w3,w1],[10,6,3,15,8,2,14,35,13,12,38])]
noncomputable def s3_D4:=(BN (BN (BL s3_G4x0) (BL s3_G4x1)) (BL s3_G4x2))
set_option maxHeartbeats 0 in theorem s3_C4x0 : K true s3_T s3_t 3 s3_D3 s3_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s3_C4x1 : K true s3_T s3_t 3 s3_D3 s3_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s3_C4x2 : K true s3_T s3_t 3 s3_D3 s3_G4x2 = true := rfl
theorem s3_I4 : LevelNT true s3_T 4 s3_D4 := (LN (LN (LL s3_B s3_W s3_I3 s3_C4x0) (LL s3_B s3_W s3_I3 s3_C4x1)) (LL s3_B s3_W s3_I3 s3_C4x2))
noncomputable def s3_G5x0:=[([w146,w5,w0,w2,w3,w1],[2,5,8,3,7,6,11,23,10,1,4,14,13,12]),([w5,w0,w21,w3,w1,w85],[1,4,6,10,17,7,16,2,40,29,43,26]),([w5,w0,w241,w2,w3,w1],[11,2,5,7,1,9,14,3,27,15,6,8,13,12,42,41,43,0]),([w126,w5,w0,w2,w3,w1],[2,5,6,14,10,8,3,11,27,32,7,13,12,41,42,39,43,0]),([w5,w0,w2,w3,w84,w10],[1,9,2,20,21,16,25,5,38,35,8,42]),([w70,w5,w0,w2,w3,w1],[1,2,5,21,8,20,11,15,4,13]),([w42,w5,w7,w2,w3,w1],[2,4,5,9,14,3,41,6,13,12,44]),([w91,w5,w0,w7,w2,w3],[2,4,9,14,1,3,38,11,6,8,7]),([w147,w5,w0,w2,w51,w1],[6,2,1,5,3,8,40,14,13])]
noncomputable def s3_G5x1:=[([w5,w0,w21,w17,w3,w1],[4,5,3,7,8,10,24,2,28,41,40,12]),([w153,w5,w0,w2,w3,w1],[2,4,5,7,3,8,10,11,1,13,12]),([w226,w5,w0,w2,w3,w1],[2,4,5,8,3,7,11,23,1,13,12]),([w123,w5,w0,w2,w3,w1],[14,3,18,1,4,8,5,2,10,7,13,12]),([w124,w5,w0,w2,w3,w1],[9,3,1,20,2,4,5,7,11,8,13,12]),([w154,w5,w2,w3,w1],[9,18,14,5,11,2,19,4,38,20,24,15,21]),([w5,w0,w2,w3,w84,w85],[1,7,4,18,19,16,25,5,38,34,39]),([w102,w5,w0,w3,w51,w1],[6,5,1,3,9,40,20,21,15,14]),([w5,w0,w2,w258,w3,w1],[10,1,4,19,6,2,7,3,29,16,18,9,12,43,39,42,0])]
noncomputable def s3_G5x2:=[([w79,w5,w0,w2,w1],[6,7,2,3,10,1,8,5,40,22,24,16,17]),([w79,w5,w0,w2,w21,w1],[6,5,1,3,2,14,40,10,18,9,19]),([w5,w0,w2,w165,w3,w1],[10,4,5,6,11,3,18,7,19,9,12,42,0])]
noncomputable def s3_G5x3:=[([w5,w0,w2,w3,w1,w286],[1,4,10,2,5,19,7,18,28,11,9,26,3,41,42,0]),([w154,w5,w2,w3,w1,w84],[2,4,9,14,6,38,17,22,16,3]),([w80,w5,w0,w21,w3,w1],[6,4,1,5,3,7,39,9,12,45])]
noncomputable def s3_G5x4:=[([w5,w0,w2,w107,w3,w1],[4,5,10,1,8,2,3,7,11,23,6,9,13,12,42,43,0]),([w5,w0,w2,w3,w270,w1],[6,11,2,5,23,3,8,20,21,13,14,39,0]),([w5,w0,w2,w51,w14,w1],[2,5,3,8,7,15,23,4,32,41,40,13]),([w145,w5,w0,w2,w3,w84],[1,9,2,14,4,6,38,8,7,3]),([w5,w0,w2,w3,w169,w1],[2,5,11,1,4,8,3,7,30,10,6,13,14,12,39,43,0]),([w5,w0,w2,w3,w1,w282],[10,1,9,4,7,5,16,17,6,31,8,22,3,41,0]),([w5,w7,w2,w3,w14,w1],[2,5,9,11,20,1,7,3,15,27,36,38,13,12,42]),([w102,w5,w0,w3,w1],[6,8,4,3,10,1,7,5,40,17,24,16,22]),([w5,w0,w2,w3,w1,w292],[6,9,16,15,4,5,1,2,10,8,20,17,12,14,3,41,39,0]),([w5,w0,w2,w3,w1,w280],[6,9,14,15,16,17,22,1,2,8,7,3,41,0])]
noncomputable def s3_G5x5:=[([w233,w5,w0,w2,w3,w1],[6,14,2,17,1,5,4,19,10,18,7,26]),([w234,w5,w0,w2,w3,w1],[6,9,4,22,1,5,2,21,15,8,20,17]),([w215,w5,w0,w2,w3,w1],[6,2,5,15,16,8,21,20,4,17]),([w91,w5,w0,w2,w3],[1,9,19,14,11,2,18,4,38,21,24,15,20])]
noncomputable def s3_G5x6:=[([w5,w0,w2,w3,w268,w1],[6,9,16,15,3,20,21,2,1,8,13,14,39,0]),([w41,w5,w0,w2,w3,w1],[1,4,5,19,7,18,10,11,2,12])]
noncomputable def s3_G5x7:=[([w5,w7,w2,w17,w3,w1],[4,5,14,11,18,1,8,3,24,30,37,38,13,12,39]),([w202,w5,w0,w2,w3,w1],[1,4,7,6,9,3,10,11,2,5,31,16,8,13,12]),([w236,w5,w0,w2,w3,w1],[6,4,9,3,11,7,1,10,29,34,8,13,12,39,43,41,42,0]),([w218,w5,w0,w2,w3,w1],[4,5,7,3,8,10,11,9,23,1,2,13,12]),([w160,w5,w0,w2,w3,w1],[4,5,6,9,23,7,3,10,30,28,8,13,12,41,39,42,43,0]),([w207,w5,w0,w2,w3,w1],[1,2,17,20,4,22,16,15,5,8]),([w200,w5,w0,w2,w3,w1],[1,2,8,6,14,3,15,16,10,4,5,7,13,12]),([w237,w5,w0,w2,w3,w1],[6,2,14,3,11,8,1,15,33,35,7,13,12,42,43,41,39,0]),([w205,w5,w0,w2,w3,w1],[1,2,4,22,18,17,10,16,5,7]),([w224,w5,w0,w2,w3,w1],[6,4,5,10,19,7,18,2,1,9,31,26,39,43]),([w5,w0,w128,w2,w3,w1],[10,4,5,8,11,14,9,3,7,6,13,12,43,0]),([w5,w0,w2,w51,w1,w10],[6,2,1,17,22,15,25,4,40,33,8,43])]
noncomputable def s3_D5:=(BN (BN (BN (BN (BL s3_G5x0) (BL s3_G5x1)) (BL s3_G5x2)) (BN (BN (BL s3_G5x3) (BL s3_G5x4)) (BL s3_G5x5))) (BN (BL s3_G5x6) (BL s3_G5x7)))
set_option maxHeartbeats 0 in theorem s3_C5x0 : K true s3_T s3_t 4 s3_D4 s3_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s3_C5x1 : K true s3_T s3_t 4 s3_D4 s3_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s3_C5x2 : K true s3_T s3_t 4 s3_D4 s3_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem s3_C5x3 : K true s3_T s3_t 4 s3_D4 s3_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem s3_C5x4 : K true s3_T s3_t 4 s3_D4 s3_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem s3_C5x5 : K true s3_T s3_t 4 s3_D4 s3_G5x5 = true := rfl
set_option maxHeartbeats 0 in theorem s3_C5x6 : K true s3_T s3_t 4 s3_D4 s3_G5x6 = true := rfl
set_option maxHeartbeats 0 in theorem s3_C5x7 : K true s3_T s3_t 4 s3_D4 s3_G5x7 = true := rfl
theorem s3_I5 : LevelNT true s3_T 5 s3_D5 := (LN (LN (LN (LN (LL s3_B s3_W s3_I4 s3_C5x0) (LL s3_B s3_W s3_I4 s3_C5x1)) (LL s3_B s3_W s3_I4 s3_C5x2)) (LN (LN (LL s3_B s3_W s3_I4 s3_C5x3) (LL s3_B s3_W s3_I4 s3_C5x4)) (LL s3_B s3_W s3_I4 s3_C5x5))) (LN (LL s3_B s3_W s3_I4 s3_C5x6) (LL s3_B s3_W s3_I4 s3_C5x7)))
noncomputable def s3_G6x0:=[([w147,w5,w0,w2,w3,w1],[40,6,1,2,3,5,8,23,7,22,15,25,17,4,41,43,0]),([w5,w0,w2,w17,w3,w1],[40,38,7,11,4,5,3,23,10,18,8,13,12,0]),([w5,w0,w2,w21,w3,w1],[40,18,19,14,10,1,5,6,4,3,24,16,2,7,22,9,41,43,0]),([w5,w0,w2,w3,w51,w1],[40,20,21,2,23,1,8,5,6,3,15,25,4,17,14,41,43,0]),([w5,w0,w2,w3,w1,w85],[38,40,16,18,7,1,4,11,17,19,26,0]),([w80,w5,w0,w2,w3,w1],[40,6,1,4,3,5,7,10,8,17,24,16,22,2,41,43,0]),([w145,w5,w0,w2,w3,w1],[38,8,7,2,4,1,18,25,16,19,21,5,20,39,42,0]),([w5,w0,w2,w3,w1,w10],[38,40,15,8,2,20,1,11,16,22,21,17,0]),([w5,w0,w7,w2,w3,w1],[38,8,7,3,11,2,4,9,14,5,24,15,1,19,21,6,39,42,0]),([w42,w5,w0,w2,w3,w1],[38,8,7,2,4,5,19,11,24,15,18,20,21,1,39,42,0]),([w5,w0,w2,w3,w1,w84],[38,8,7,2,4,1,25,18,16,5,20,17,22,3,39,42,0]),([w5,w0,w2,w3,w14,w1],[40,38,15,8,2,5,3,10,20,7,13,12,0])]
noncomputable def s3_D6:=(BL s3_G6x0)
set_option maxHeartbeats 0 in theorem s3_C6x0 : K true s3_T s3_t 5 s3_D5 s3_G6x0 = true := rfl
theorem s3_I6 : LevelNT true s3_T 6 s3_D6 := (LL s3_B s3_W s3_I5 s3_C6x0)
noncomputable def s3_G7x0:=[([w5,w0,w2,w3,w1],[10,6,9,14,3,15,5,38,2,1,4,40,8,7,17,22,16,18,20,19,21,0])]
noncomputable def s3_D7:=(BL s3_G7x0)
set_option maxHeartbeats 0 in theorem s3_C7x0 : K true s3_T s3_t 6 s3_D6 s3_G7x0 = true := rfl
theorem s3_I7 : LevelNT true s3_T 7 s3_D7 := (LL s3_B s3_W s3_I6 s3_C7x0)
theorem s3_L : LowN true s3_R s3_T 8 := lowSearchT s3_B s3_I7 48 (rfl)
def s4_T : Nat := 0xfeeeeeeefaa8e8a8feeeeeeefaa8e8a8
def s4_R : List Nat := [0,1,2,3,4,5]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14),(4,9,25),(5,1,33)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,8,[0,1,2,3,5])]
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) s4_B s3_B s3_L rfl,by simp⟩
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s4_t : Tabs := (1,0,s4_C.map (mkCut true s4_Z),RE,RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D7 : BTree StP := BL []
theorem s4_I7 : LevelNT true s4_T 7 s4_D7 := levelEmpty
noncomputable def s4_G8x0:=[([w5,w0,w2,w3,w1,w4],[1])]
noncomputable def s4_D8:=(BL s4_G8x0)
set_option maxHeartbeats 0 in theorem s4_C8x0 : K true s4_T s4_t 7 s4_D7 s4_G8x0 = true := rfl
theorem s4_I8 : LevelNT true s4_T 8 s4_D8 := (LL s4_B s4_W s4_I7 s4_C8x0)
theorem s4_L : LowN true s4_R s4_T 9 := lowSearchT s4_B s4_I8 47 (rfl)
def s5_T : Nat := 0xe8a8e8a8e8a8e8a8e8a8e8a8e8a8e8a8
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2])]
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=8) s5_B s1_B s1_L rfl,by simp⟩
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s5_t : Tabs := (1,0,s5_C.map (mkCut true s5_Z),RE,RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D3 : BTree StP := BL []
theorem s5_I3 : LevelNT true s5_T 3 s5_D3 := levelEmpty
noncomputable def s5_G4x0:=[([w5,w0,w2,w3],[1])]
noncomputable def s5_D4:=(BL s5_G4x0)
set_option maxHeartbeats 0 in theorem s5_C4x0 : K true s5_T s5_t 3 s5_D3 s5_G4x0 = true := rfl
theorem s5_I4 : LevelNT true s5_T 4 s5_D4 := (LL s5_B s5_W s5_I3 s5_C4x0)
theorem s5_L : LowN true s5_R s5_T 5 := lowSearchT s5_B s5_I4 5 (rfl)
def s6_T : Nat := 0xeee8eee8eee8eee8eee8eee8eee8eee8
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,3])]
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s6_B s1_B s1_L rfl,by simp⟩
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s6_t : Tabs := (1,0,s6_C.map (mkCut true s6_Z),RE,RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D3 : BTree StP := BL []
theorem s6_I3 : LevelNT true s6_T 3 s6_D3 := levelEmpty
noncomputable def s6_G4x0:=[([w5,w0,w2,w3],[1])]
noncomputable def s6_D4:=(BL s6_G4x0)
set_option maxHeartbeats 0 in theorem s6_C4x0 : K true s6_T s6_t 3 s6_D3 s6_G4x0 = true := rfl
theorem s6_I4 : LevelNT true s6_T 4 s6_D4 := (LL s6_B s6_W s6_I3 s6_C4x0)
theorem s6_L : LowN true s6_R s6_T 5 := lowSearchT s6_B s6_I4 5 (rfl)
def s7_T : Nat := 0xeee8eae8eee8eae8eee8eae8eee8eae8
def s7_R : List Nat := [0,1,2,3,4]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,10,26)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0,1,3,4]),(0xff000000ff000000ff000000ff,4,[0,1,2]),(0xffff0000ffff0000ffff0000ffff0000,5,[0,1,2,3])]
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s7_B s5_B s5_L rfl,mkSlice (w:=0) s7_B s1_B s1_L rfl,mkSlice (w:=16) s7_B s6_B s6_L rfl,by simp⟩
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (1,[])) (RL (0,[]))) (RL (2,[])))
def s7_t : Tabs := (3,20,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RN (RN (RL (6,10)) (RL (19,18))) (RL (5,1))) (RN (RL (5,4)) (RL (6,12)))) (RN (RN (RN (RL (9,1)) (RL (3,0))) (RL (21,20))) (RN (RL (3,2)) (RL (26,18))))) (RN (RN (RN (RN (RL (6,4)) (RL (19,17))) (RL (9,10))) (RN (RL (3,1)) (RL (25,17)))) (RN (RN (RN (RL (6,2)) (RL (11,10))) (RL (22,20))) (RN (RL (21,17)) (RL (9,8)))))),RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D3 : BTree StP := BL []
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := levelEmpty
noncomputable def s7_G4x0:=[([w41,w5,w0,w3,w1],[7,6,3,11,12,14,21,1,20,13,22]),([w5,w0,w38,w3,w1],[5,2,4,3,8,11,12,14,10,16,13,1]),([w5,w0,w2,w96,w1],[5,2,4,3,8,11,12,14,10,16,13,1]),([w70,w5,w0,w2,w1],[7,6,9,4,17,18,8,21,5,2,1,10,22,23])]
noncomputable def s7_D4:=(BL s7_G4x0)
set_option maxHeartbeats 0 in theorem s7_C4x0 : K true s7_T s7_t 3 s7_D3 s7_G4x0 = true := rfl
theorem s7_I4 : LevelNT true s7_T 4 s7_D4 := (LL s7_B s7_W s7_I3 s7_C4x0)
noncomputable def s7_G5x0:=[([w35,w5,w0,w2,w3,w1],[9,3,2,5,4,11,12,8,14,7,6,21,10,16,13,1,22,23,0]),([w5,w0,w7,w2,w3,w1],[9,3,15,7,6,4,17,18,8,10,5,2,21,1,22,23,0]),([w42,w5,w0,w2,w3,w1],[9,3,15,4,2,7,17,12,8,5,6,19,1,21,22]),([w56,w5,w0,w2,w3,w1],[4,15,3,8,5,6,11,18,7,2,19,1,21,22])]
noncomputable def s7_D5:=(BL s7_G5x0)
set_option maxHeartbeats 0 in theorem s7_C5x0 : K true s7_T s7_t 4 s7_D4 s7_G5x0 = true := rfl
theorem s7_I5 : LevelNT true s7_T 5 s7_D5 := (LL s7_B s7_W s7_I4 s7_C5x0)
noncomputable def s7_G6x0:=[([w5,w0,w2,w3,w1],[21,23,5,3,15,2,7,22,6,9,4,1,0])]
noncomputable def s7_D6:=(BL s7_G6x0)
set_option maxHeartbeats 0 in theorem s7_C6x0 : K true s7_T s7_t 5 s7_D5 s7_G6x0 = true := rfl
theorem s7_I6 : LevelNT true s7_T 6 s7_D6 := (LL s7_B s7_W s7_I5 s7_C6x0)
theorem s7_L : LowN true s7_R s7_T 7 := lowSearchT s7_B s7_I6 48 (rfl)
def s8_T : Nat := 0xe8a8e888e8a8e888e8a8e888e8a8e888
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,5,21)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,5,[0,1,3,4]),(0xff000000ff000000ff000000ff00,4,[0,1,2]),(0xffff0000ffff0000ffff0000ffff0000,5,[0,1,2,3])]
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) s8_B s2_B s2_L rfl,mkSlice (w:=8) s8_B s1_B s1_L rfl,mkSlice (w:=16) s8_B s5_B s5_L rfl,by simp⟩
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (1,[])) (RL (0,[]))) (RL (2,[])))
def s8_t : Tabs := (3,18,s8_C.map (mkCut true s8_Z),(RN (RN (RN (RN (RN (RL (3,2)) (RL (3,0))) (RL (14,22))) (RN (RL (14,12)) (RL (19,17)))) (RN (RN (RL (21,17)) (RL (13,12))) (RN (RL (14,10)) (RL (21,20))))) (RN (RN (RN (RN (RL (3,1)) (RL (7,17))) (RL (13,9))) (RN (RL (14,6)) (RL (21,22)))) (RN (RN (RL (13,5)) (RL (19,18))) (RN (RL (21,5)) (RL (14,28)))))),RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D3 : BTree StP := BL []
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := levelEmpty
noncomputable def s8_G4x0:=[([w5,w0,w163,w3,w1],[1,2,10,4,8,6,7,3,14,12,13,9]),([w5,w0,w131,w2,w1],[1,2,4,10,3,7,12,6,13,14,20]),([w125,w5,w0,w2,w1],[1,2,3,8,11,5,10,9,12,13,19]),([w157,w5,w0,w3,w1],[1,2,3,4,8,11,5,10,12,18,9])]
noncomputable def s8_D4:=(BL s8_G4x0)
set_option maxHeartbeats 0 in theorem s8_C4x0 : K true s8_T s8_t 3 s8_D3 s8_G4x0 = true := rfl
theorem s8_I4 : LevelNT true s8_T 4 s8_D4 := (LL s8_B s8_W s8_I3 s8_C4x0)
noncomputable def s8_G5x0:=[([w35,w5,w0,w2,w3,w1],[10,4,8,5,11,7,6,3,1,2,14,15,16,9,19,21,20,0]),([w5,w0,w7,w2,w3,w1],[10,4,8,1,2,7,6,3,14,11,12,5,13,9,19,21,20,0]),([w42,w5,w0,w2,w3,w1],[7,3,6,8,4,5,1,11,2,17,12,16,9,19,20]),([w56,w5,w0,w2,w3,w1],[10,4,8,7,6,11,2,3,1,5,17,15,13,9,19,20])]
noncomputable def s8_D5:=(BL s8_G5x0)
set_option maxHeartbeats 0 in theorem s8_C5x0 : K true s8_T s8_t 4 s8_D4 s8_G5x0 = true := rfl
theorem s8_I5 : LevelNT true s8_T 5 s8_D5 := (LL s8_B s8_W s8_I4 s8_C5x0)
noncomputable def s8_G6x0:=[([w5,w0,w2,w3,w1],[19,3,1,2,21,6,20,11,5,7,4,0])]
noncomputable def s8_D6:=(BL s8_G6x0)
set_option maxHeartbeats 0 in theorem s8_C6x0 : K true s8_T s8_t 5 s8_D5 s8_G6x0 = true := rfl
theorem s8_I6 : LevelNT true s8_T 6 s8_D6 := (LL s8_B s8_W s8_I5 s8_C6x0)
theorem s8_L : LowN true s8_R s8_T 7 := lowSearchT s8_B s8_I6 48 (rfl)
def s9_T : Nat := 0xe888e888e888e888e888e888e888e888
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,1,3])]
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) s9_B s1_B s1_L rfl,by simp⟩
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s9_t : Tabs := (1,0,s9_C.map (mkCut true s9_Z),RE,RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D3 : BTree StP := BL []
theorem s9_I3 : LevelNT true s9_T 3 s9_D3 := levelEmpty
noncomputable def s9_G4x0:=[([w5,w0,w2,w3],[1])]
noncomputable def s9_D4:=(BL s9_G4x0)
set_option maxHeartbeats 0 in theorem s9_C4x0 : K true s9_T s9_t 3 s9_D3 s9_G4x0 = true := rfl
theorem s9_I4 : LevelNT true s9_T 4 s9_D4 := (LL s9_B s9_W s9_I3 s9_C4x0)
theorem s9_L : LowN true s9_R s9_T 5 := lowSearchT s9_B s9_I4 5 (rfl)
def s10_T : Nat := 0xeae8ea88eae8ea88eae8ea88eae8ea88
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,1,9),(4,5,21)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,5,[0,1,3,4]),(0xff00ff00ff00ff00ff00ff00ff00ff,5,[0,1,2,4]),(0xffff0000ffff0000ffff0000ffff0000,5,[0,1,2,3]),(0xffff0000ffff0000ffff0000ffff,5,[0,1,3,2])]
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) s10_B s6_B s6_L rfl,mkSlice (w:=0) s10_B s9_B s9_L rfl,mkSlice (w:=16) s10_B s2_B s2_L rfl,mkSlice (w:=0) s10_B s5_B s5_L rfl,by simp⟩
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (2,[])) (RL (0,[]))) (RN (RL (3,[])) (RL (1,[]))))
def s10_t : Tabs := (4,17,s10_C.map (mkCut true s10_Z),(RN (RN (RN (RN (RN (RL (14,10)) (RL (19,10))) (RL (21,5))) (RN (RL (3,1)) (RL (9,10)))) (RN (RN (RL (9,8)) (RL (19,17))) (RN (RL (14,6)) (RL (21,20))))) (RN (RN (RN (RL (21,17)) (RL (3,2))) (RN (RL (13,5)) (RL (22,20)))) (RN (RN (RL (14,12)) (RL (19,18))) (RN (RL (9,17)) (RL (3,0)))))),RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D3 : BTree StP := BL []
theorem s10_I3 : LevelNT true s10_T 3 s10_D3 := levelEmpty
noncomputable def s10_G4x0:=[([w5,w0,w163,w3,w1],[3,2,1,12,5,7,11,6,8,9]),([w5,w0,w2,w96,w1],[3,4,2,1,7,9,6,13,17,14,8]),([w70,w5,w0,w2,w1],[10,5,1,2,3,4,12,11,19,18]),([w157,w5,w0,w3,w1],[3,1,2,12,5,6,11,4,8,9])]
noncomputable def s10_D4:=(BL s10_G4x0)
set_option maxHeartbeats 0 in theorem s10_C4x0 : K true s10_T s10_t 3 s10_D3 s10_G4x0 = true := rfl
theorem s10_I4 : LevelNT true s10_T 4 s10_D4 := (LL s10_B s10_W s10_I3 s10_C4x0)
noncomputable def s10_G5x0:=[([w35,w5,w0,w2,w3,w1],[1,6,9,2,7,4,3,10,5,13,15,14,8,20,21,18,19,0]),([w5,w0,w7,w2,w3,w1],[2,6,9,1,7,10,5,13,3,12,4,11,8,20,21,19,18,0]),([w42,w5,w0,w2,w3,w1],[1,2,6,9,7,4,10,3,5,16,12,14,8,19,18]),([w56,w5,w0,w2,w3,w1],[2,1,7,9,6,3,5,10,4,16,15,11,8,19,18])]
noncomputable def s10_D5:=(BL s10_G5x0)
set_option maxHeartbeats 0 in theorem s10_C5x0 : K true s10_T s10_t 4 s10_D4 s10_G5x0 = true := rfl
theorem s10_I5 : LevelNT true s10_T 5 s10_D5 := (LL s10_B s10_W s10_I4 s10_C5x0)
noncomputable def s10_G6x0:=[([w5,w0,w2,w3,w1],[3,20,5,18,21,4,1,6,10,2,7,19,0])]
noncomputable def s10_D6:=(BL s10_G6x0)
set_option maxHeartbeats 0 in theorem s10_C6x0 : K true s10_T s10_t 5 s10_D5 s10_G6x0 = true := rfl
theorem s10_I6 : LevelNT true s10_T 6 s10_D6 := (LL s10_B s10_W s10_I5 s10_C6x0)
theorem s10_L : LowN true s10_R s10_T 7 := lowSearchT s10_B s10_I6 48 (rfl)
def s11_T : Nat := 0xe8e8e8a8e8e8e8a8e8e8e8a8e8e8e8a8
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14),(4,6,22)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,5,[0,1,2,3])]
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s11_B s5_B s5_L rfl,by simp⟩
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s11_t : Tabs := (1,0,s11_C.map (mkCut true s11_Z),RE,RE)
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s11_D4 : BTree StP := BL []
theorem s11_I4 : LevelNT true s11_T 4 s11_D4 := levelEmpty
noncomputable def s11_G5x0:=[([w5,w0,w2,w3,w1],[1])]
noncomputable def s11_D5:=(BL s11_G5x0)
set_option maxHeartbeats 0 in theorem s11_C5x0 : K true s11_T s11_t 4 s11_D4 s11_G5x0 = true := rfl
theorem s11_I5 : LevelNT true s11_T 5 s11_D5 := (LL s11_B s11_W s11_I4 s11_C5x0)
theorem s11_L : LowN true s11_R s11_T 6 := lowSearchT s11_B s11_I5 48 (rfl)
def s12_T : Nat := 0xeeeaece8eeeaece8eeeaece8eeeaece8
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,1,17)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,5,[0,1,2,4])]
theorem s12_Y : ∀ s ∈ s12_Z, SliceN true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s12_B s2_B s2_L rfl,by simp⟩
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s12_t : Tabs := (1,0,s12_C.map (mkCut true s12_Z),RE,RE)
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s12_D4 : BTree StP := BL []
theorem s12_I4 : LevelNT true s12_T 4 s12_D4 := levelEmpty
noncomputable def s12_G5x0:=[([w5,w0,w2,w3,w1],[1])]
noncomputable def s12_D5:=(BL s12_G5x0)
set_option maxHeartbeats 0 in theorem s12_C5x0 : K true s12_T s12_t 4 s12_D4 s12_G5x0 = true := rfl
theorem s12_I5 : LevelNT true s12_T 5 s12_D5 := (LL s12_B s12_W s12_I4 s12_C5x0)
theorem s12_L : LowN true s12_R s12_T 6 := lowSearchT s12_B s12_I5 48 (rfl)
def s13_T : Nat := 0xeac8eac8eac8eac8eac8eac8eac8eac8
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := []
theorem s13_Y : ∀ s ∈ s13_Z, SliceN true s13_R s13_T s := by
  intro s hs; cases hs
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s13_t : Tabs := (0,9,s13_C.map (mkCut true s13_Z),(RN (RN (RN (RN (RL (3,2)) (RL (9,5))) (RL (9,8))) (RN (RL (9,12)) (RL (6,12)))) (RN (RN (RL (3,1)) (RL (6,4))) (RN (RL (6,2)) (RL (9,1))))),RE)
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s13_D2 : BTree StP := BL []
theorem s13_I2 : LevelNT true s13_T 2 s13_D2 := levelEmpty
noncomputable def s13_G3x0:=[([w5,w0,w2,w3],[1,2,4,5,8,3,6,7,9])]
noncomputable def s13_D3:=(BL s13_G3x0)
set_option maxHeartbeats 0 in theorem s13_C3x0 : K true s13_T s13_t 2 s13_D2 s13_G3x0 = true := rfl
theorem s13_I3 : LevelNT true s13_T 3 s13_D3 := (LL s13_B s13_W s13_I2 s13_C3x0)
theorem s13_L : LowN true s13_R s13_T 4 := lowSearchT s13_B s13_I3 5 (rfl)
def s14_T : Nat := 0xeee8eae8eee8c8c8eee8eae8eee8c8c8
def s14_R : List Nat := [0,1,2,3,4,5]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,17,25),(4,5,21),(5,5,37)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := [(0xffffffff00000000ffffffff00000000,7,[0,1,2,3,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,7,[0,1,3,4,5]),(0xffffffff00000000ffffffff,7,[1,0,4,2,3]),(0xff00ff00ff00ff00ff00ff00ff00ff,6,[1,0,2,4,5]),(0xff00ff00ff00ff00ff00ff00ff00ff00,6,[0,1,4,2,5]),(0xff000000ff000000ff000000ff00,4,[0,1,2,5]),(0xff00000000000000ff0000,4,[0,1,2]),(0xff000000ff000000ff000000ff,5,[1,0,2,5])]
theorem s14_Y : ∀ s ∈ s14_Z, SliceN true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=32) s14_B s7_B s7_L rfl,mkSlice (w:=0) s14_B s8_B s8_L rfl,mkSlice (w:=0) s14_B s10_B s10_L rfl,mkSlice (w:=0) s14_B s11_B s11_L rfl,mkSlice (w:=8) s14_B s12_B s12_L rfl,mkSlice (w:=8) s14_B s13_B s13_L rfl,mkSlice (w:=16) s14_B s1_B s1_L rfl,mkSlice (w:=0) s14_B s5_B s5_L rfl,by simp⟩
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (6,[])) (RL (2,[(0,0,1)]))) (RL (2,[]))) (RN (RN (RL (0,[(2,0,1)])) (RL (1,[(0,0,1),(2,2,5)]))) (RL (2,[(1,0,1),(3,4,5)])))) (RN (RN (RN (RL (1,[])) (RL (1,[(0,0,1),(2,3,5)]))) (RL (0,[(1,0,1),(0,4,5)]))) (RN (RL (0,[(1,0,1),(3,2,5)])) (RL (2,[(2,0,1)]))))) (RN (RN (RN (RN (RL (7,[])) (RL (2,[(0,0,1),(2,2,5)]))) (RL (0,[(1,0,1),(3,4,5)]))) (RN (RN (RL (0,[(3,0,1)])) (RL (0,[(0,0,1),(1,3,5)]))) (RL (1,[(1,0,1),(3,2,5)])))) (RN (RN (RN (RL (1,[(0,0,1)])) (RL (1,[(0,0,1),(1,3,5)]))) (RL (1,[(1,0,1),(0,3,5)]))) (RN (RL (2,[(0,0,1),(1,3,5)])) (RL (0,[(1,0,1)])))))) (RN (RN (RN (RN (RN (RL (4,[])) (RL (0,[(0,0,1)]))) (RL (1,[(2,0,1)]))) (RN (RN (RL (1,[(1,0,1)])) (RL (2,[(0,0,1),(1,4,5)]))) (RL (1,[(3,0,1)])))) (RN (RN (RN (RL (5,[])) (RL (0,[(0,0,1),(1,4,5)]))) (RL (2,[(1,0,1),(0,2,5)]))) (RN (RL (2,[(1,0,1),(3,3,5)])) (RL (1,[(1,0,1),(0,2,5)]))))) (RN (RN (RN (RN (RL (0,[])) (RL (0,[(0,0,1),(2,4,5)]))) (RL (1,[(1,0,1),(3,3,5)]))) (RN (RN (RL (0,[(0,0,1),(1,2,5)])) (RL (1,[(0,0,1),(1,2,5)]))) (RL (0,[(1,0,1),(0,3,5)])))) (RN (RN (RN (RL (3,[])) (RL (0,[(0,0,1),(2,3,5)]))) (RL (0,[(1,0,1),(3,3,5)]))) (RN (RL (2,[(3,0,1)])) (RL (2,[(1,0,1)])))))))
def s14_t : Tabs := (44,44,s14_C.map (mkCut true s14_Z),(RN (RN (RN (RN (RN (RN (RL (26,10)) (RL (11,9))) (RL (11,10))) (RN (RN (RL (6,10)) (RL (7,10))) (RL (3,33)))) (RN (RN (RN (RL (25,17)) (RL (19,18))) (RL (6,36))) (RN (RL (37,33)) (RL (41,10))))) (RN (RN (RN (RN (RL (6,2)) (RL (37,9))) (RL (26,18))) (RN (RN (RL (26,42)) (RL (3,32))) (RL (3,0)))) (RN (RN (RN (RL (21,20)) (RL (11,12))) (RL (35,34))) (RN (RL (25,24)) (RL (3,18)))))) (RN (RN (RN (RN (RN (RL (21,5)) (RL (3,17))) (RL (21,17))) (RN (RN (RL (37,13)) (RL (41,9))) (RL (26,24)))) (RN (RN (RN (RL (6,4)) (RL (11,13))) (RL (6,12))) (RN (RL (37,36)) (RL (3,5))))) (RN (RN (RN (RN (RL (37,5)) (RL (38,36))) (RL (3,9))) (RN (RN (RL (3,1)) (RL (35,32))) (RL (14,10)))) (RN (RN (RN (RL (6,5)) (RL (35,36))) (RL (41,33))) (RN (RL (3,2)) (RL (19,17))))))),RE)
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s14_D4 : BTree StP := BL []
theorem s14_I4 : LevelNT true s14_T 4 s14_D4 := levelEmpty
noncomputable def s14_G5x0:=[([w5,w0,w38,w277,w1,w4],[6,7,1,10,19,2,24,9,8,15,14,26,21,3,35,11]),([w211,w41,w5,w0,w1,w4],[7,6,1,10,16,12,2,5,24,35,9,14,21,11,52])]
noncomputable def s14_G5x1:=[([w158,w5,w0,w38,w3,w4],[1,7,4,2,6,3,5,13,11,8,15,14,22,21,9,10]),([w220,w41,w5,w0,w1,w4],[7,6,2,10,17,1,5,3,13,20,24,14,21,11,46]),([w70,w41,w5,w0,w1,w4],[3,17,5,12,1,4,2,13,23,6,10,8,25,11,46]),([w91,w41,w5,w0,w3,w4],[3,7,2,4,1,5,13,17,12,11,9,23,20,25,10]),([w219,w5,w0,w38,w1,w4],[7,6,2,10,1,15,19,24,18,9,8,14,3,21,13,11]),([w125,w5,w0,w38,w1,w4],[7,6,5,3,2,4,1,13,15,22,9,10,8,14,21,11]),([w41,w5,w0,w12,w3,w4],[3,16,2,6,5,4,1,13,14,17,22,21,11,10,50])]
noncomputable def s14_G5x2:=[([w42,w0,w38,w3,w1,w4],[16,1,5,4,2,18,7,6,8,15,14,39,40,41,23,10,11]),([w0,w7,w38,w3,w1,w4],[18,1,4,5,8,15,14,2,17,6,38,29,23,10,11]),([w5,w0,w38,w96,w1,w4],[6,7,3,1,5,4,2,13,8,15,14,22,21,9,10,11]),([w5,w0,w38,w3,w138,w4],[6,7,3,1,5,4,2,13,8,15,14,22,21,9,10,11]),([w5,w0,w2,w96,w138,w4],[6,7,3,1,5,4,2,13,8,15,14,22,21,9,10,11]),([w41,w5,w0,w131,w1,w4],[7,6,3,5,1,4,17,2,13,14,20,21,10,11,46]),([w91,w70,w5,w0,w2,w4],[2,4,1,16,12,5,3,13,11,20,9,10,8,23,25,45]),([w156,w0,w2,w3,w1,w4],[7,8,18,19,1,4,2,6,3,5,29,9,13,10,11,49,46,47,48]),([w156,w5,w2,w3,w1,w4],[6,8,3,5,2,4,1,13,7,19,29,9,10,11,49,46,45,48])]
noncomputable def s14_D5:=(BN (BL s14_G5x0) (BN (BL s14_G5x1) (BL s14_G5x2)))
set_option maxHeartbeats 0 in theorem s14_C5x0 : K true s14_T s14_t 4 s14_D4 s14_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C5x1 : K true s14_T s14_t 4 s14_D4 s14_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C5x2 : K true s14_T s14_t 4 s14_D4 s14_G5x2 = true := rfl
theorem s14_I5 : LevelNT true s14_T 5 s14_D5 := (LN (LL s14_B s14_W s14_I4 s14_C5x0) (LN (LL s14_B s14_W s14_I4 s14_C5x1) (LL s14_B s14_W s14_I4 s14_C5x2)))
noncomputable def s14_G6x0:=[([w125,w35,w5,w0,w2,w1,w4],[3,2,4,5,1,7,6,15,84,22,9,16,12,8,85,45,46,47,0]),([w5,w0,w131,w7,w2,w1,w4],[18,2,4,1,5,16,12,3,72,8,17,7,20,6,9,45,46,74,47,0]),([w70,w5,w0,w7,w2,w1,w4],[3,1,4,5,2,17,12,18,23,68,20,9,8,15,26,52,71,50,69,0]),([w41,w5,w0,w7,w3,w1,w4],[5,2,4,3,1,13,16,12,57,9,8,7,17,6,20,49,58,0])]
noncomputable def s14_G6x1:=[([w5,w0,w38,w3,w1,w4],[7,6,3,19,1,4,2,24,18,26,56,15,30,28,14,59,0]),([w35,w5,w0,w38,w3,w1,w4],[5,1,4,3,2,6,7,56,18,30,8,15,22,9,49,59,0]),([w35,w5,w0,w2,w3,w138,w4],[3,5,1,6,7,82,2,15,31,34,45,8,22,9,83,47,0]),([w158,w35,w5,w0,w2,w3,w4],[4,3,5,1,2,7,6,80,15,16,12,8,22,9,81,45,47,50,79,0])]
noncomputable def s14_G6x2:=[([w41,w5,w0,w3,w1,w4],[7,18,6,5,2,4,1,17,33,57,3,19,42,32,24,46,58,0]),([w5,w0,w12,w7,w2,w3,w4],[18,5,4,2,1,16,12,3,65,8,14,17,6,20,9,45,67,47,50,66,0]),([w42,w35,w0,w2,w3,w1,w4],[3,1,5,4,2,13,16,7,6,8,15,14,27,17,31,23,22,21,9,10,11,48,0]),([w56,w35,w5,w2,w3,w1,w4],[18,5,1,4,2,3,12,6,7,8,22,21,27,30,20,34,25,15,14,9,13,10,11,48]),([w35,w5,w0,w2,w96,w1,w4],[3,1,4,2,5,6,7,87,15,17,20,8,22,9,88,52,50,86,0]),([w35,w0,w7,w2,w3,w1,w4],[3,1,19,4,16,8,15,14,2,13,12,17,31,23,6,5,29,9,10,11,0]),([w35,w5,w7,w2,w3,w1,w4],[3,5,1,4,12,8,26,36,2,13,16,30,20,34,25,7,19,29,9,10,11,0]),([w42,w5,w7,w2,w3,w1,w4],[3,5,2,4,1,13,26,36,12,16,8,20,25,27,17,23,9,10,11,48]),([w56,w0,w7,w2,w3,w1,w4],[3,1,5,4,2,13,15,14,16,12,8,17,23,27,20,25,9,10,11,48]),([w91,w5,w0,w7,w2,w3,w4],[4,18,5,1,2,16,12,3,63,8,7,17,26,20,9,45,47,64,0]),([w42,w56,w0,w2,w3,w1,w4],[3,1,19,4,2,13,5,12,7,14,6,16,23,27,43,9,10,11,0]),([w42,w56,w5,w2,w3,w1,w4],[3,5,2,4,1,13,19,7,12,25,16,6,21,27,44,9,10,11,0])]
noncomputable def s14_D6:=(BN (BL []) (BN (BL s14_G6x0) (BN (BL s14_G6x1) (BL s14_G6x2))))
set_option maxHeartbeats 0 in theorem s14_C6x0 : K true s14_T s14_t 5 s14_D5 s14_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x1 : K true s14_T s14_t 5 s14_D5 s14_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x2 : K true s14_T s14_t 5 s14_D5 s14_G6x2 = true := rfl
theorem s14_I6 : LevelNT true s14_T 6 s14_D6 := (LN levelEmpty (LN (LL s14_B s14_W s14_I5 s14_C6x0) (LN (LL s14_B s14_W s14_I5 s14_C6x1) (LL s14_B s14_W s14_I5 s14_C6x2))))
noncomputable def s14_G7x0:=[([w35,w5,w0,w2,w3,w1,w4],[3,5,1,4,6,7,2,78,18,26,19,51,45,15,14,28,24,77,16,12,46,47,8,53,55,0]),([w5,w0,w7,w2,w3,w1,w4],[3,19,1,4,16,12,2,24,18,75,54,45,17,37,33,32,28,76,8,7,6,46,47,55,53,0]),([w42,w5,w0,w2,w3,w1,w4],[3,19,1,4,2,24,18,6,16,53,26,62,60,17,37,28,47,7,12,27,46,45,51,54,0]),([w56,w5,w0,w2,w3,w1,w4],[18,5,2,4,1,28,19,7,12,55,15,70,73,14,33,32,24,47,16,6,27,46,45,54,51,0])]
noncomputable def s14_D7:=(BL s14_G7x0)
set_option maxHeartbeats 0 in theorem s14_C7x0 : K true s14_T s14_t 6 s14_D6 s14_G7x0 = true := rfl
theorem s14_I7 : LevelNT true s14_T 7 s14_D7 := (LL s14_B s14_W s14_I6 s14_C7x0)
noncomputable def s14_G8x0:=[([w5,w0,w2,w3,w1,w4],[7,49,6,2,48,19,1,24,18,47,46,16,12,3,45,61,9,0])]
noncomputable def s14_D8:=(BL s14_G8x0)
set_option maxHeartbeats 0 in theorem s14_C8x0 : K true s14_T s14_t 7 s14_D7 s14_G8x0 = true := rfl
theorem s14_I8 : LevelNT true s14_T 8 s14_D8 := (LL s14_B s14_W s14_I7 s14_C8x0)
theorem s14_L : LowN true s14_R s14_T 9 := lowSearchT s14_B s14_I8 47 (rfl)
def s15_T : Nat := 0xfeeefeeafeeefcc8feeefeeafeeefcc8
def s15_R : List Nat := [0,1,2,3,4,5]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,2,10),(4,1,17),(5,1,33)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := [(0xffffffff00000000ffffffff,8,[1,0,2,3,4])]
theorem s15_Y : ∀ s ∈ s15_Z, SliceN true s15_R s15_T s := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s15_B s3_B s3_L rfl,by simp⟩
def s15_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s15_t : Tabs := (1,0,s15_C.map (mkCut true s15_Z),RE,RE)
theorem s15_W : TabsP true s15_R s15_T s15_t := ⟨cutsGoodT s15_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s15_D7 : BTree StP := BL []
theorem s15_I7 : LevelNT true s15_T 7 s15_D7 := levelEmpty
noncomputable def s15_G8x0:=[([w5,w0,w2,w3,w1,w4],[1])]
noncomputable def s15_D8:=(BL s15_G8x0)
set_option maxHeartbeats 0 in theorem s15_C8x0 : K true s15_T s15_t 7 s15_D7 s15_G8x0 = true := rfl
theorem s15_I8 : LevelNT true s15_T 8 s15_D8 := (LL s15_B s15_W s15_I7 s15_C8x0)
theorem s15_L : LowN true s15_R s15_T 9 := lowSearchT s15_B s15_I8 47 (rfl)
def s16_T : Nat := 0xfeeafce8feeafce8feeafce8feeafce8
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,1,17)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := [(0x33333333333333333333333333333333,4,[0,2,3,4]),(0x55550000555500005555000055550000,4,[1,2,3]),(0xff00ff00ff00ff00ff00ff00ff00ff,5,[0,1,2,4]),(0xffff0000ffff0000ffff0000ffff,5,[1,2,0,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,3,4])]
theorem s16_Y : ∀ s ∈ s16_Z, SliceN true s16_R s16_T s := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s16_B s13_B s13_L rfl,mkSlice (w:=16) s16_B s1_B s1_L rfl,mkSlice (w:=0) s16_B s2_B s2_L rfl,mkSlice (w:=0) s16_B s6_B s6_L rfl,mkSlice (w:=0) s16_B s13_B s13_L rfl,by simp⟩
def s16_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (0,[])) (RL (4,[]))) (RL (2,[]))) (RN (RL (1,[])) (RL (3,[]))))
def s16_t : Tabs := (5,14,s16_C.map (mkCut true s16_Z),(RN (RN (RN (RN (RL (5,4)) (RL (12,4))) (RN (RL (10,2)) (RL (10,8)))) (RN (RN (RL (3,2)) (RL (17,1))) (RL (25,24)))) (RN (RN (RN (RL (6,4)) (RL (6,18))) (RN (RL (3,1)) (RL (17,9)))) (RN (RN (RL (6,2)) (RL (17,24))) (RL (6,20))))),RE)
theorem s16_W : TabsP true s16_R s16_T s16_t := ⟨cutsGoodT s16_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s16_D3 : BTree StP := BL []
theorem s16_I3 : LevelNT true s16_T 3 s16_D3 := levelEmpty
noncomputable def s16_G4x0:=[([w71,w5,w0,w2,w1],[1,2,12,5,11,13,4,3,8,10,16,15])]
noncomputable def s16_D4:=(BL s16_G4x0)
set_option maxHeartbeats 0 in theorem s16_C4x0 : K true s16_T s16_t 3 s16_D3 s16_G4x0 = true := rfl
theorem s16_I4 : LevelNT true s16_T 4 s16_D4 := (LL s16_B s16_W s16_I3 s16_C4x0)
noncomputable def s16_G5x0:=[([w5,w0,w2,w17,w3,w1],[3,5,11,7,4,2,9,1,6,8,10,14,15,16,17,18,0])]
noncomputable def s16_D5:=(BL s16_G5x0)
set_option maxHeartbeats 0 in theorem s16_C5x0 : K true s16_T s16_t 4 s16_D4 s16_G5x0 = true := rfl
theorem s16_I5 : LevelNT true s16_T 5 s16_D5 := (LL s16_B s16_W s16_I4 s16_C5x0)
noncomputable def s16_G6x0:=[([w5,w0,w2,w3,w1],[16,6,4,5,1,7,9,17,2,15,3,18,19,0])]
noncomputable def s16_D6:=(BL s16_G6x0)
set_option maxHeartbeats 0 in theorem s16_C6x0 : K true s16_T s16_t 5 s16_D5 s16_G6x0 = true := rfl
theorem s16_I6 : LevelNT true s16_T 6 s16_D6 := (LL s16_B s16_W s16_I5 s16_C6x0)
theorem s16_L : LowN true s16_R s16_T 7 := lowSearchT s16_B s16_I6 48 (rfl)
def s17_T : Nat := 0xfeeefae8feeefae8feeefae8feeefae8
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := [(0x33333333333333333333333333333333,5,[0,2,3,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0,1,4,3]),(0xff00ff00ff00ff00ff00ff00ff00ff,5,[0,1,2,4]),(0xffff0000ffff0000ffff0000ffff,5,[0,2,1,3])]
theorem s17_Y : ∀ s ∈ s17_Z, SliceN true s17_R s17_T s := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s17_B s2_B s2_L rfl,mkSlice (w:=0) s17_B s2_B s2_L rfl,mkSlice (w:=0) s17_B s6_B s6_L rfl,mkSlice (w:=0) s17_B s6_B s6_L rfl,by simp⟩
def s17_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RN (RL (1,[])) (RL (3,[]))))
def s17_t : Tabs := (4,12,s17_C.map (mkCut true s17_Z),(RN (RN (RN (RN (RL (5,4)) (RL (17,1))) (RL (5,1))) (RN (RN (RL (3,1)) (RL (12,24))) (RL (9,1)))) (RN (RN (RN (RL (6,4)) (RL (18,24))) (RL (12,4))) (RN (RN (RL (6,2)) (RL (18,10))) (RL (18,2))))),RE)
theorem s17_W : TabsP true s17_R s17_T s17_t := ⟨cutsGoodT s17_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s17_D5 : BTree StP := BL []
theorem s17_I5 : LevelNT true s17_T 5 s17_D5 := levelEmpty
noncomputable def s17_G6x0:=[([w5,w0,w2,w3,w1],[1,14,2,6,8,13,16,15,3,7,9,4,5,10,11,12])]
noncomputable def s17_D6:=(BL s17_G6x0)
set_option maxHeartbeats 0 in theorem s17_C6x0 : K true s17_T s17_t 5 s17_D5 s17_G6x0 = true := rfl
theorem s17_I6 : LevelNT true s17_T 6 s17_D6 := (LL s17_B s17_W s17_I5 s17_C6x0)
theorem s17_L : LowN true s17_R s17_T 7 := lowSearchT s17_B s17_I6 48 (rfl)
def s18_T : Nat := 0xeae8eac8eae8eac8eae8eac8eae8eac8
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,5,21)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,5,[1,0,2,4])]
theorem s18_Y : ∀ s ∈ s18_Z, SliceN true s18_R s18_T s := by
  unfold s18_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s18_B s5_B s5_L rfl,by simp⟩
def s18_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s18_t : Tabs := (1,0,s18_C.map (mkCut true s18_Z),RE,RE)
theorem s18_W : TabsP true s18_R s18_T s18_t := ⟨cutsGoodT s18_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s18_D4 : BTree StP := BL []
theorem s18_I4 : LevelNT true s18_T 4 s18_D4 := levelEmpty
noncomputable def s18_G5x0:=[([w5,w0,w2,w3,w1],[1])]
noncomputable def s18_D5:=(BL s18_G5x0)
set_option maxHeartbeats 0 in theorem s18_C5x0 : K true s18_T s18_t 4 s18_D4 s18_G5x0 = true := rfl
theorem s18_I5 : LevelNT true s18_T 5 s18_D5 := (LL s18_B s18_W s18_I4 s18_C5x0)
theorem s18_L : LowN true s18_R s18_T 6 := lowSearchT s18_B s18_I5 48 (rfl)
def s19_T : Nat := 0xeae8e8e8eae8e8e8eae8e8e8eae8e8e8
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,17,25),(4,9,25)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
def s19_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,5,[0,1,2,3])]
theorem s19_Y : ∀ s ∈ s19_Z, SliceN true s19_R s19_T s := by
  unfold s19_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) s19_B s2_B s2_L rfl,by simp⟩
def s19_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s19_t : Tabs := (1,0,s19_C.map (mkCut true s19_Z),RE,RE)
theorem s19_W : TabsP true s19_R s19_T s19_t := ⟨cutsGoodT s19_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s19_D4 : BTree StP := BL []
theorem s19_I4 : LevelNT true s19_T 4 s19_D4 := levelEmpty
noncomputable def s19_G5x0:=[([w5,w0,w2,w3,w1],[1])]
noncomputable def s19_D5:=(BL s19_G5x0)
set_option maxHeartbeats 0 in theorem s19_C5x0 : K true s19_T s19_t 4 s19_D4 s19_G5x0 = true := rfl
theorem s19_I5 : LevelNT true s19_T 5 s19_D5 := (LL s19_B s19_W s19_I4 s19_C5x0)
theorem s19_L : LowN true s19_R s19_T 6 := lowSearchT s19_B s19_I5 48 (rfl)
def s20_T : Nat := 0xfeeafeeafeeafeeafeeafeeafeeafeea
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
def s20_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s20_Y : ∀ s ∈ s20_Z, SliceN true s20_R s20_T s := by
  unfold s20_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s20_B s1_B s1_L rfl,by simp⟩
def s20_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s20_t : Tabs := (1,0,s20_C.map (mkCut true s20_Z),RE,RE)
theorem s20_W : TabsP true s20_R s20_T s20_t := ⟨cutsGoodT s20_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s20_D3 : BTree StP := BL []
theorem s20_I3 : LevelNT true s20_T 3 s20_D3 := levelEmpty
noncomputable def s20_G4x0:=[([w5,w0,w2,w3],[1])]
noncomputable def s20_D4:=(BL s20_G4x0)
set_option maxHeartbeats 0 in theorem s20_C4x0 : K true s20_T s20_t 3 s20_D3 s20_G4x0 = true := rfl
theorem s20_I4 : LevelNT true s20_T 4 s20_D4 := (LL s20_B s20_W s20_I3 s20_C4x0)
theorem s20_L : LowN true s20_R s20_T 5 := lowSearchT s20_B s20_I4 5 (rfl)
def s21_T : Nat := 0xfeeefeeafeeefeeafeeefeeafeeefeea
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,2,18)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
def s21_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,5,[0,1,2,3])]
theorem s21_Y : ∀ s ∈ s21_Z, SliceN true s21_R s21_T s := by
  unfold s21_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s21_B s20_B s20_L rfl,by simp⟩
def s21_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s21_t : Tabs := (1,0,s21_C.map (mkCut true s21_Z),RE,RE)
theorem s21_W : TabsP true s21_R s21_T s21_t := ⟨cutsGoodT s21_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s21_D4 : BTree StP := BL []
theorem s21_I4 : LevelNT true s21_T 4 s21_D4 := levelEmpty
noncomputable def s21_G5x0:=[([w5,w0,w2,w3,w1],[1])]
noncomputable def s21_D5:=(BL s21_G5x0)
set_option maxHeartbeats 0 in theorem s21_C5x0 : K true s21_T s21_t 4 s21_D4 s21_G5x0 = true := rfl
theorem s21_I5 : LevelNT true s21_T 5 s21_D5 := (LL s21_B s21_W s21_I4 s21_C5x0)
theorem s21_L : LowN true s21_R s21_T 6 := lowSearchT s21_B s21_I5 48 (rfl)
def s22_T : Nat := 0xfeeefae8feecfae8feeefae8feecfae8
def s22_R : List Nat := [0,1,2,3,4,5]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,2,18),(5,17,49)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
def s22_Z : List SliceD := [(0xffffffff00000000ffffffff,7,[1,0,2,3,4]),(0xff00ff00ff00ff00ff00ff00ff00ff,7,[1,0,2,4,5]),(0xffffffff00000000ffffffff00000000,7,[0,1,2,3,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,6,[0,1,4,3,5]),(0xffff000000000000ffff,5,[0,2,1,3]),(0x33333333333333333333333333333333,6,[0,2,3,4,5]),(0x55555555000000005555555500000000,4,[1,2,3,4]),(0xffff0000ffff0000ffff0000ffff0000,6,[1,0,2,3,5]),(0x33330000333300003333000033330000,5,[0,2,3,5]),(0x3333000000000000333300000000,4,[0,2,3])]
theorem s22_Y : ∀ s ∈ s22_Z, SliceN true s22_R s22_T s := by
  unfold s22_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s22_B s16_B s16_L rfl,mkSlice (w:=0) s22_B s7_B s7_L rfl,mkSlice (w:=32) s22_B s17_B s17_L rfl,mkSlice (w:=0) s22_B s18_B s18_L rfl,mkSlice (w:=0) s22_B s6_B s6_L rfl,mkSlice (w:=0) s22_B s19_B s19_L rfl,mkSlice (w:=32) s22_B s13_B s13_L rfl,mkSlice (w:=16) s22_B s21_B s21_L rfl,mkSlice (w:=16) s22_B s2_B s2_L rfl,mkSlice (w:=32) s22_B s1_B s1_L rfl,by simp⟩
def s22_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (6,[])) (RL (0,[(3,0,1)]))) (RL (1,[(3,2,3)]))) (RN (RL (5,[])) (RL (0,[(1,0,2)])))) (RN (RN (RL (1,[])) (RL (1,[(3,0,2)]))) (RN (RL (4,[(1,2,3)])) (RL (3,[(2,0,3)]))))) (RN (RN (RN (RN (RL (4,[])) (RL (0,[(1,0,1)]))) (RL (0,[(1,2,4)]))) (RN (RL (3,[(1,1,3)])) (RL (0,[(2,1,2)])))) (RN (RN (RL (7,[])) (RL (1,[(1,0,2)]))) (RN (RL (0,[(1,1,2),(3,3,5)])) (RL (0,[(1,1,2)])))))) (RN (RN (RN (RN (RN (RL (9,[])) (RL (2,[(1,0,1)]))) (RL (2,[(1,2,4)]))) (RN (RL (2,[])) (RL (0,[])))) (RN (RN (RL (3,[])) (RL (0,[(1,0,3)]))) (RN (RL (1,[(3,0,1)])) (RL (2,[(1,0,2)]))))) (RN (RN (RN (RL (8,[])) (RL (1,[(1,2,3)]))) (RN (RL (1,[(1,0,1)])) (RL (1,[(2,1,2)])))) (RN (RN (RL (0,[(1,0,1),(1,0,3)])) (RL (0,[(1,0,2),(1,0,3)]))) (RN (RL (2,[(1,0,2),(3,3,5)])) (RL (1,[(1,1,2)])))))))
def s22_t : Tabs := (35,55,s22_C.map (mkCut true s22_Z),(RN (RN (RN (RN (RN (RN (RL (49,33)) (RL (21,17))) (RN (RL (37,33)) (RL (18,48)))) (RN (RN (RL (6,2)) (RL (50,24))) (RL (11,10)))) (RN (RN (RN (RL (5,4)) (RL (26,48))) (RN (RL (5,33)) (RL (12,10)))) (RN (RN (RL (5,17)) (RL (26,10))) (RL (38,34))))) (RN (RN (RN (RN (RL (18,24)) (RL (12,36))) (RN (RL (9,17)) (RL (38,40)))) (RN (RN (RL (3,2)) (RL (18,17))) (RL (18,16)))) (RN (RN (RN (RL (6,4)) (RL (18,20))) (RN (RL (9,33)) (RL (35,36)))) (RN (RN (RL (37,36)) (RL (28,24))) (RL (49,52)))))) (RN (RN (RN (RN (RN (RL (18,2)) (RL (25,17))) (RN (RL (9,8)) (RL (12,40)))) (RN (RN (RL (3,1)) (RL (3,33))) (RL (35,33)))) (RN (RN (RN (RL (12,4)) (RL (14,10))) (RN (RL (12,24)) (RL (19,4)))) (RN (RN (RL (49,17)) (RL (12,0))) (RL (38,36))))) (RN (RN (RN (RN (RL (5,1)) (RL (41,40))) (RN (RL (50,56)) (RL (22,20)))) (RN (RN (RL (35,34)) (RL (49,48))) (RL (21,20)))) (RN (RN (RN (RL (9,1)) (RL (9,0))) (RL (41,33))) (RN (RN (RL (12,8)) (RL (5,0))) (RL (49,56))))))),RE)
theorem s22_W : TabsP true s22_R s22_T s22_t := ⟨cutsGoodT s22_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s22_D3 : BTree StP := BL []
theorem s22_I3 : LevelNT true s22_T 3 s22_D3 := levelEmpty
noncomputable def s22_G4x0:=[([w7,w135,w14,w1,w4],[3,15,4,1,12,2,6,56,59])]
noncomputable def s22_D4:=(BL s22_G4x0)
set_option maxHeartbeats 0 in theorem s22_C4x0 : K true s22_T s22_t 3 s22_D3 s22_G4x0 = true := rfl
theorem s22_I4 : LevelNT true s22_T 4 s22_D4 := (LL s22_B s22_W s22_I3 s22_C4x0)
noncomputable def s22_G5x0:=[([w80,w7,w2,w14,w1,w4],[10,1,3,15,2,6,9,11,12,29,18,4,22,56]),([w5,w128,w2,w14,w1,w4],[5,1,12,16,10,3,2,29,6,57,22,56]),([w41,w5,w2,w14,w1,w4],[5,7,14,1,12,10,2,16,4,41,22,51,23,68,59])]
noncomputable def s22_G5x1:=[([w5,w2,w107,w14,w1,w4],[1,10,14,11,4,2,3,5,18,12,16,7,13,21,41,23,60,68]),([w5,w0,w2,w167,w1,w4],[5,3,4,1,14,2,43,31,56,15,39,37,13,21,61,58,60,64,62]),([w150,w5,w0,w2,w1,w4],[5,8,7,4,1,2,12,26,6,17,3,13,65,62]),([w212,w5,w0,w2,w1,w4],[5,1,12,2,4,14,9,7,3,37,13,21,56,58]),([w5,w0,w243,w2,w1,w4],[5,1,4,8,2,12,10,26,6,17,3,7,13,65,62])]
noncomputable def s22_G5x2:=[([w7,w2,w21,w14,w1,w4],[3,15,10,2,1,4,11,17,12,9,6,13,43,56]),([w5,w21,w17,w14,w1,w4],[3,17,8,1,2,5,9,15,24,11,7,39,57]),([w148,w5,w0,w2,w1,w4],[7,11,1,4,2,5,3,12,30,17,56,13,58,61]),([w5,w0,w135,w14,w1,w4],[5,9,1,2,4,3,6,15,20,32,7,56,57,59,0]),([w124,w7,w2,w14,w1,w4],[9,3,15,2,17,1,11,12,10,24,13,56]),([w123,w5,w2,w14,w1,w4],[4,10,2,1,14,7,9,5,3,18,36,13,21,23,57]),([w103,w5,w17,w14,w1,w4],[5,3,17,1,2,12,9,7,30,57,61]),([w152,w5,w0,w14,w1,w4],[5,9,1,2,12,4,3,20,8,24,7,57,59]),([w7,w21,w17,w3,w1,w4],[5,11,10,8,2,1,55,12,6,24,56,54,25,19,64]),([w126,w7,w2,w14,w1,w4],[4,2,3,15,11,6,1,12,17,18,10,9,13,56,59,0])]
noncomputable def s22_D5:=(BN (BL s22_G5x0) (BN (BL s22_G5x1) (BL s22_G5x2)))
set_option maxHeartbeats 0 in theorem s22_C5x0 : K true s22_T s22_t 4 s22_D4 s22_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s22_C5x1 : K true s22_T s22_t 4 s22_D4 s22_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s22_C5x2 : K true s22_T s22_t 4 s22_D4 s22_G5x2 = true := rfl
theorem s22_I5 : LevelNT true s22_T 5 s22_D5 := (LN (LL s22_B s22_W s22_I4 s22_C5x0) (LN (LL s22_B s22_W s22_I4 s22_C5x1) (LL s22_B s22_W s22_I4 s22_C5x2)))
noncomputable def s22_G6x0:=[([w80,w5,w0,w2,w14,w1,w4],[1,2,3,8,9,5,6,15,20,29,11,4,57,48,16,7,22,56,63,0]),([w5,w2,w17,w14,w1,w4],[57,11,7,8,1,3,9,5,79,18,59,66,60,0]),([w41,w5,w0,w2,w3,w1,w4],[8,5,1,10,14,12,6,7,2,16,4,42,22,50,19,23,58,56,62,0]),([w5,w0,w2,w14,w171,w1,w4],[5,1,14,2,11,9,44,3,6,16,7,20,4,22,29,35,76,66,57,63]),([w80,w0,w7,w2,w3,w1,w4],[8,1,10,9,11,5,56,16,2,12,18,4,6,28,22,19,0]),([w5,w7,w2,w17,w3,w1,w4],[8,1,14,6,11,7,9,10,2,59,56,12,53,30,29,23,0]),([w5,w0,w128,w2,w3,w1,w4],[11,8,1,9,10,56,16,2,5,12,6,58,22,19,62,0])]
noncomputable def s22_G6x1:=[([w103,w5,w0,w2,w14,w1,w4],[5,14,1,12,2,4,3,6,9,7,20,46,13,21,35,57,60,61,63,0]),([w5,w0,w2,w107,w3,w1,w4],[8,1,5,10,4,2,12,26,6,17,24,18,7,27,16,13,58,19,65,60,62,0]),([w5,w0,w2,w14,w169,w1,w4],[4,1,2,11,9,3,8,12,20,17,24,18,32,5,10,13,57,69,63,66,59,0])]
noncomputable def s22_G6x2:=[([w5,w0,w2,w165,w3,w1,w4],[11,8,1,7,4,2,56,27,5,12,3,6,13,19,58,60,0]),([w79,w5,w0,w2,w21,w1,w4],[7,1,14,2,8,3,5,4,26,71,31,25,16,13,56,60,70]),([w79,w5,w0,w2,w1,w4],[25,3,16,2,14,1,28,7,33,71,84,10,70,38,64,58,62,60,0])]
noncomputable def s22_G6x3:=[([w5,w0,w2,w21,w14,w1,w4],[1,2,3,8,4,5,15,20,6,17,31,11,7,9,13,57,56,63,0]),([w5,w7,w2,w14,w1,w4],[57,9,10,6,2,3,11,1,4,14,16,63,59,60,0]),([w124,w5,w0,w2,w14,w1,w4],[4,14,1,2,9,3,5,8,11,40,15,10,20,13,21,23,57,60,56,63,0]),([w126,w5,w0,w2,w14,w1,w4],[4,14,1,3,2,9,5,6,11,8,57,32,15,7,20,13,21,60,66,59,63,56,0]),([w146,w5,w0,w2,w14,w1,w4],[9,1,2,17,11,3,6,12,20,5,18,40,7,13,67,57,63,56]),([w0,w7,w2,w21,w3,w1,w4],[8,2,10,5,4,11,1,26,6,15,17,12,24,31,28,13,25,19,56,64,0]),([w42,w0,w2,w21,w3,w1,w4],[8,1,4,2,7,56,11,5,15,27,10,18,3,6,13,25,19]),([w5,w0,w21,w17,w3,w1,w4],[8,1,2,5,9,7,4,6,15,30,24,56,38,57,19,61,0]),([w153,w5,w0,w2,w3,w1,w4],[8,5,1,4,14,25,2,9,27,7,12,3,49,6,13,21,19,23,56,60,58,0]),([w123,w5,w0,w2,w3,w1,w4],[6,7,9,2,14,1,8,10,4,5,18,36,42,13,21,19,23,58,65,0])]
noncomputable def s22_D6:=(BN (BL s22_G6x0) (BN (BL s22_G6x1) (BN (BL s22_G6x2) (BL s22_G6x3))))
set_option maxHeartbeats 0 in theorem s22_C6x0 : K true s22_T s22_t 5 s22_D5 s22_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s22_C6x1 : K true s22_T s22_t 5 s22_D5 s22_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem s22_C6x2 : K true s22_T s22_t 5 s22_D5 s22_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem s22_C6x3 : K true s22_T s22_t 5 s22_D5 s22_G6x3 = true := rfl
theorem s22_I6 : LevelNT true s22_T 6 s22_D6 := (LN (LL s22_B s22_W s22_I5 s22_C6x0) (LN (LL s22_B s22_W s22_I5 s22_C6x1) (LN (LL s22_B s22_W s22_I5 s22_C6x2) (LL s22_B s22_W s22_I5 s22_C6x3))))
noncomputable def s22_G7x0:=[([w223,w5,w0,w2,w3,w4],[57,11,9,72,45,1,61,6,10,4,8,26,7,3,58,62]),([w5,w0,w2,w14,w1,w4],[57,11,9,2,8,1,5,4,3,6,77,20,66,59,60,0]),([w80,w5,w0,w2,w3,w1,w4],[56,10,8,1,9,14,47,5,52,83,2,61,34,4,28,15,3,82,64,62,58,65,0]),([w5,w0,w2,w21,w3,w1,w4],[10,8,1,14,5,4,2,27,85,87,61,6,28,33,34,86,56,7,3,64,58,62,0]),([w5,w0,w2,w3,w85,w4],[59,11,73,8,10,13,75,7,22,61,6,1,74,3,56,58]),([w5,w0,w7,w2,w3,w1,w4],[57,9,8,1,6,14,11,16,2,10,4,67,59,90,56,61,89,0]),([w42,w5,w0,w2,w3,w1,w4],[57,56,4,8,7,11,69,27,14,59,6,10,3,88,61,0]),([w5,w0,w2,w17,w3,w1,w4],[57,11,6,2,8,9,1,18,7,61,78,80,30,5,56,59,0])]
noncomputable def s22_D7:=(BL s22_G7x0)
set_option maxHeartbeats 0 in theorem s22_C7x0 : K true s22_T s22_t 6 s22_D6 s22_G7x0 = true := rfl
theorem s22_I7 : LevelNT true s22_T 7 s22_D7 := (LL s22_B s22_W s22_I6 s22_C7x0)
noncomputable def s22_G8x0:=[([w5,w0,w2,w3,w1,w4],[5,65,7,9,8,2,60,25,1,10,62,4,6,81,58,64,61,3,13,19,0])]
noncomputable def s22_D8:=(BL s22_G8x0)
set_option maxHeartbeats 0 in theorem s22_C8x0 : K true s22_T s22_t 7 s22_D7 s22_G8x0 = true := rfl
theorem s22_I8 : LevelNT true s22_T 8 s22_D8 := (LL s22_B s22_W s22_I7 s22_C8x0)
theorem s22_L : LowN true s22_R s22_T 9 := lowSearchT s22_B s22_I8 47 (rfl)
def s23_T : Nat := 0xeae8eac8eae8aa88eae8eac8eae8aa88
def s23_R : List Nat := [0,1,2,3,4,5]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,17,21),(3,1,9),(4,5,21),(5,6,38)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
def s23_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,7,[1,0,2,4,5])]
theorem s23_Y : ∀ s ∈ s23_Z, SliceN true s23_R s23_T s := by
  unfold s23_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s23_B s8_B s8_L rfl,by simp⟩
def s23_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s23_t : Tabs := (1,0,s23_C.map (mkCut true s23_Z),RE,RE)
theorem s23_W : TabsP true s23_R s23_T s23_t := ⟨cutsGoodT s23_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s23_D6 : BTree StP := BL []
theorem s23_I6 : LevelNT true s23_T 6 s23_D6 := levelEmpty
noncomputable def s23_G7x0:=[([w5,w0,w2,w3,w1,w4],[1])]
noncomputable def s23_D7:=(BL s23_G7x0)
set_option maxHeartbeats 0 in theorem s23_C7x0 : K true s23_T s23_t 6 s23_D6 s23_G7x0 = true := rfl
theorem s23_I7 : LevelNT true s23_T 7 s23_D7 := (LL s23_B s23_W s23_I6 s23_C7x0)
theorem s23_L : LowN true s23_R s23_T 8 := lowSearchT s23_B s23_I7 47 (rfl)
def s24_T : Nat := 0xfeeafcc8feeafcc8feeafcc8feeafcc8
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,2,10),(4,1,17)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := rfl
def s24_Z : List SliceD := [(0x55550000555500005555000055550000,4,[1,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,3,4]),(0xff00ff00ff00ff00ff00ff00ff00ff,4,[0,1,2,4]),(0xffff0000ffff0000ffff0000ffff,5,[1,2,3,0])]
theorem s24_Y : ∀ s ∈ s24_Z, SliceN true s24_R s24_T s := by
  unfold s24_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) s24_B s1_B s1_L rfl,mkSlice (w:=0) s24_B s13_B s13_L rfl,mkSlice (w:=0) s24_B s13_B s13_L rfl,mkSlice (w:=0) s24_B s2_B s2_L rfl,by simp⟩
def s24_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (2,[])) (RL (1,[]))) (RN (RL (0,[])) (RL (3,[]))))
def s24_t : Tabs := (4,22,s24_C.map (mkCut true s24_Z),(RN (RN (RN (RN (RN (RL (3,2)) (RL (17,9))) (RL (6,20))) (RN (RN (RL (6,4)) (RL (10,18))) (RL (12,5)))) (RN (RN (RN (RL (12,4)) (RL (10,24))) (RL (21,20))) (RN (RL (17,16)) (RL (6,18))))) (RN (RN (RN (RN (RL (17,1)) (RL (3,1))) (RL (25,24))) (RN (RN (RL (12,8)) (RL (12,20))) (RL (12,9)))) (RN (RN (RN (RL (10,2)) (RL (12,16))) (RL (10,8))) (RN (RL (6,2)) (RL (21,5)))))),RE)
theorem s24_W : TabsP true s24_R s24_T s24_t := ⟨cutsGoodT s24_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s24_D3 : BTree StP := BL []
theorem s24_I3 : LevelNT true s24_T 3 s24_D3 := levelEmpty
noncomputable def s24_G4x0:=[([w71,w5,w0,w2,w1],[1,8,7,4,5,2,6,14,9,15,24,23]),([w103,w5,w0,w3,w1],[1,6,10,5,4,2,3,7,9,20,24,23])]
noncomputable def s24_D4:=(BL s24_G4x0)
set_option maxHeartbeats 0 in theorem s24_C4x0 : K true s24_T s24_t 3 s24_D3 s24_G4x0 = true := rfl
theorem s24_I4 : LevelNT true s24_T 4 s24_D4 := (LL s24_B s24_W s24_I3 s24_C4x0)
noncomputable def s24_G5x0:=[([w5,w0,w2,w17,w3,w1],[7,4,2,1,3,16,5,11,13,25,9,6,17,23,0]),([w92,w5,w0,w2,w3,w1],[1,8,10,2,6,12,3,4,14,19,15,17,23,24,26]),([w122,w5,w0,w2,w3,w1],[1,4,2,11,3,5,16,25,8,13,9,17,24,26]),([w5,w0,w2,w3,w61,w1],[5,7,2,18,11,16,3,13,1,25,12,9,22,23]),([w5,w0,w2,w3,w14,w1],[7,6,2,1,8,4,12,14,10,19,15,3,21,23,25,24,26,0])]
noncomputable def s24_D5:=(BL s24_G5x0)
set_option maxHeartbeats 0 in theorem s24_C5x0 : K true s24_T s24_t 4 s24_D4 s24_G5x0 = true := rfl
theorem s24_I5 : LevelNT true s24_T 5 s24_D5 := (LL s24_B s24_W s24_I4 s24_C5x0)
noncomputable def s24_G6x0:=[([w5,w0,w2,w3,w1],[24,18,6,3,7,8,4,1,5,11,10,12,26,25,23,0])]
noncomputable def s24_D6:=(BL s24_G6x0)
set_option maxHeartbeats 0 in theorem s24_C6x0 : K true s24_T s24_t 5 s24_D5 s24_G6x0 = true := rfl
theorem s24_I6 : LevelNT true s24_T 6 s24_D6 := (LL s24_B s24_W s24_I5 s24_C6x0)
theorem s24_L : LowN true s24_R s24_T 7 := lowSearchT s24_B s24_I6 48 (rfl)
def s25_T : Nat := 0xeac8e8c8eac8e8c8eac8e8c8eac8e8c8
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,5,13),(4,9,25)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := rfl
def s25_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,5,[0,1,2,4])]
theorem s25_Y : ∀ s ∈ s25_Z, SliceN true s25_R s25_T s := by
  unfold s25_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=8) s25_B s2_B s2_L rfl,by simp⟩
def s25_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s25_t : Tabs := (1,0,s25_C.map (mkCut true s25_Z),RE,RE)
theorem s25_W : TabsP true s25_R s25_T s25_t := ⟨cutsGoodT s25_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s25_D4 : BTree StP := BL []
theorem s25_I4 : LevelNT true s25_T 4 s25_D4 := levelEmpty
noncomputable def s25_G5x0:=[([w5,w0,w2,w3,w1],[1])]
noncomputable def s25_D5:=(BL s25_G5x0)
set_option maxHeartbeats 0 in theorem s25_C5x0 : K true s25_T s25_t 4 s25_D4 s25_G5x0 = true := rfl
theorem s25_I5 : LevelNT true s25_T 5 s25_D5 := (LL s25_B s25_W s25_I4 s25_C5x0)
theorem s25_L : LowN true s25_R s25_T 6 := lowSearchT s25_B s25_I5 48 (rfl)
def s26_T : Nat := 0xeaaac080eaaac080eaaac080eaaac080
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,6,14),(4,1,17)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := rfl
def s26_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,1,3,4])]
theorem s26_Y : ∀ s ∈ s26_Z, SliceN true s26_R s26_T s := by
  unfold s26_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) s26_B s13_B s13_L rfl,by simp⟩
def s26_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s26_t : Tabs := (1,0,s26_C.map (mkCut true s26_Z),RE,RE)
theorem s26_W : TabsP true s26_R s26_T s26_t := ⟨cutsGoodT s26_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s26_D3 : BTree StP := BL []
theorem s26_I3 : LevelNT true s26_T 3 s26_D3 := levelEmpty
noncomputable def s26_G4x0:=[([w5,w0,w2,w3,w1],[1])]
noncomputable def s26_D4:=(BL s26_G4x0)
set_option maxHeartbeats 0 in theorem s26_C4x0 : K true s26_T s26_t 3 s26_D3 s26_G4x0 = true := rfl
theorem s26_I4 : LevelNT true s26_T 4 s26_D4 := (LL s26_B s26_W s26_I3 s26_C4x0)
theorem s26_L : LowN true s26_R s26_T 5 := lowSearchT s26_B s26_I4 48 (rfl)
def s27_T : Nat := 0xfeeefaeafeeefaeafeeefaeafeeefaea
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,4,12),(4,2,18)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := rfl
def s27_Z : List SliceD := []
theorem s27_Y : ∀ s ∈ s27_Z, SliceN true s27_R s27_T s := by
  intro s hs; cases hs
def s27_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s27_t : Tabs := (0,14,s27_C.map (mkCut true s27_Z),(RN (RN (RN (RN (RL (1,0)) (RL (12,4))) (RN (RL (1,16)) (RL (18,2)))) (RN (RN (RL (1,4)) (RL (12,8))) (RL (6,2)))) (RN (RN (RN (RL (1,2)) (RL (18,16))) (RN (RL (6,4)) (RL (18,10)))) (RN (RN (RL (1,8)) (RL (12,24))) (RL (18,24))))),RE)
theorem s27_W : TabsP true s27_R s27_T s27_t := ⟨cutsGoodT s27_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s27_D3 : BTree StP := BL []
theorem s27_I3 : LevelNT true s27_T 3 s27_D3 := levelEmpty
noncomputable def s27_G4x0:=[([w5,w0,w2,w3,w1],[1,6,7,9,13,10,2,3,4,5,8,11,12,14])]
noncomputable def s27_D4:=(BL s27_G4x0)
set_option maxHeartbeats 0 in theorem s27_C4x0 : K true s27_T s27_t 3 s27_D3 s27_G4x0 = true := rfl
theorem s27_I4 : LevelNT true s27_T 4 s27_D4 := (LL s27_B s27_W s27_I3 s27_C4x0)
theorem s27_L : LowN true s27_R s27_T 5 := lowSearchT s27_B s27_I4 48 (rfl)
def s28_T : Nat := 0xeaaac888eaaac888eaaac888eaaac888
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,1,17)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := rfl
def s28_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2,4])]
theorem s28_Y : ∀ s ∈ s28_Z, SliceN true s28_R s28_T s := by
  unfold s28_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=8) s28_B s13_B s13_L rfl,by simp⟩
def s28_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s28_t : Tabs := (1,0,s28_C.map (mkCut true s28_Z),RE,RE)
theorem s28_W : TabsP true s28_R s28_T s28_t := ⟨cutsGoodT s28_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s28_D3 : BTree StP := BL []
theorem s28_I3 : LevelNT true s28_T 3 s28_D3 := levelEmpty
noncomputable def s28_G4x0:=[([w5,w0,w2,w3,w1],[1])]
noncomputable def s28_D4:=(BL s28_G4x0)
set_option maxHeartbeats 0 in theorem s28_C4x0 : K true s28_T s28_t 3 s28_D3 s28_G4x0 = true := rfl
theorem s28_I4 : LevelNT true s28_T 4 s28_D4 := (LL s28_B s28_W s28_I3 s28_C4x0)
theorem s28_L : LowN true s28_R s28_T 5 := lowSearchT s28_B s28_I4 48 (rfl)
def s29_T : Nat := 0xfeeafcc8fce8fcc8feeafcc8fce8fcc8
def s29_R : List Nat := [0,1,2,3,4,5]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,2,10),(4,5,21),(5,17,49)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := rfl
def s29_Z : List SliceD := [(0xffffffff00000000ffffffff,7,[1,2,3,0,4]),(0xffffffff00000000ffffffff00000000,7,[0,1,2,3,4]),(0xffff0000ffff0000ffff0000ffff0000,7,[0,1,2,3,5]),(0xff00ff00ff00ff00ff00ff00ff00ff,6,[0,1,2,4,5]),(0x55550000000000005555000000000000,4,[1,2,3]),(0x33333333333333333333333333333333,5,[2,0,4,5,3]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1,2,4,5,3]),(0x22222222222222222222222222222222,4,[2,4,5,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[1,0,4,5,3]),(0xffff000000000000ffff00000000,5,[1,2,3,0])]
theorem s29_Y : ∀ s ∈ s29_Z, SliceN true s29_R s29_T s := by
  unfold s29_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s29_B s7_B s7_L rfl,mkSlice (w:=32) s29_B s24_B s24_L rfl,mkSlice (w:=16) s29_B s16_B s16_L rfl,mkSlice (w:=0) s29_B s25_B s25_L rfl,mkSlice (w:=48) s29_B s1_B s1_L rfl,mkSlice (w:=0) s29_B s26_B s26_L rfl,mkSlice (w:=1) s29_B s27_B s27_L rfl,mkSlice (w:=1) s29_B s13_B s13_L rfl,mkSlice (w:=0) s29_B s28_B s28_L rfl,mkSlice (w:=32) s29_B s2_B s2_L rfl,by simp⟩
def s29_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (4,[])) (RL (2,[(2,2,3)]))) (RN (RL (0,[(1,0,2)])) (RL (1,[(0,1,2)])))) (RN (RN (RL (0,[(1,0,1),(2,5,2)])) (RL (0,[(0,3,4)]))) (RL (1,[(1,1,2),(0,3,5)])))) (RN (RN (RN (RL (9,[])) (RL (0,[(1,2,3),(0,3,4)]))) (RN (RL (2,[(3,1,2)])) (RL (0,[(2,0,3)])))) (RN (RN (RL (2,[(1,1,2)])) (RL (1,[(0,1,2),(1,0,5)]))) (RL (0,[(2,0,2)]))))) (RN (RN (RN (RN (RL (3,[])) (RL (1,[(2,2,3)]))) (RN (RL (1,[(2,1,2)])) (RL (0,[(1,0,1)])))) (RN (RN (RL (0,[(3,0,4)])) (RL (1,[]))) (RL (1,[(1,1,3),(3,2,5)])))) (RN (RN (RN (RL (0,[])) (RL (0,[(1,2,3),(2,1,2)]))) (RL (1,[(3,1,2)]))) (RN (RN (RL (1,[(1,1,2),(3,3,5)])) (RL (1,[(0,1,2),(1,3,5)]))) (RL (0,[(1,1,2)])))))) (RN (RN (RN (RN (RN (RL (7,[])) (RL (0,[(2,1,2)]))) (RN (RL (2,[(1,1,2),(3,3,5)])) (RL (0,[(1,1,3),(0,3,4)])))) (RN (RN (RL (0,[(2,0,3),(0,3,4)])) (RL (0,[(1,1,3)]))) (RL (1,[(1,1,3)])))) (RN (RN (RN (RL (5,[])) (RL (0,[(1,2,3)]))) (RN (RL (0,[(3,0,1)])) (RL (0,[(1,0,3)])))) (RN (RN (RL (3,[(0,0,3)])) (RL (0,[(1,0,1),(0,2,5)]))) (RL (2,[(1,2,3)]))))) (RN (RN (RN (RN (RL (8,[])) (RL (0,[(0,0,1),(1,2,5)]))) (RN (RL (0,[(2,0,1)])) (RL (1,[(1,1,2)])))) (RN (RN (RL (2,[])) (RL (0,[(0,0,1),(1,3,5)]))) (RL (1,[(2,1,3)])))) (RN (RN (RN (RL (6,[])) (RL (0,[(0,3,4),(1,0,5)]))) (RL (2,[(1,1,3)]))) (RN (RN (RL (3,[(3,1,3)])) (RL (0,[(0,0,1)]))) (RL (1,[(1,2,3)])))))))
def s29_t : Tabs := (54,58,s29_C.map (mkCut true s29_Z),(RN (RN (RN (RN (RN (RN (RL (21,5)) (RL (22,34))) (RN (RL (12,40)) (RL (53,52)))) (RN (RN (RL (57,41)) (RL (11,17))) (RN (RL (57,25)) (RL (3,0))))) (RN (RN (RN (RL (6,2)) (RL (7,5))) (RN (RL (44,40)) (RL (6,0)))) (RN (RN (RL (3,1)) (RL (3,9))) (RL (49,48))))) (RN (RN (RN (RN (RL (49,17)) (RL (3,5))) (RN (RL (57,56)) (RL (14,2)))) (RN (RN (RL (11,9)) (RL (22,36))) (RL (11,25)))) (RN (RN (RN (RL (10,2)) (RL (26,18))) (RN (RL (10,18)) (RL (22,20)))) (RN (RN (RL (3,17)) (RL (19,17))) (RL (6,5)))))) (RN (RN (RN (RN (RN (RL (21,20)) (RL (6,20))) (RN (RL (21,17)) (RL (26,40)))) (RN (RN (RL (12,4)) (RL (6,36))) (RN (RL (42,34)) (RL (28,20))))) (RN (RN (RN (RL (6,4)) (RL (12,0))) (RN (RL (12,8)) (RL (21,25)))) (RN (RN (RL (35,34)) (RL (10,9))) (RL (12,36))))) (RN (RN (RN (RN (RL (3,2)) (RL (19,18))) (RN (RL (10,34)) (RL (14,4)))) (RN (RN (RL (49,33)) (RL (13,5))) (RL (10,40)))) (RN (RN (RN (RL (13,9)) (RL (44,36))) (RN (RL (12,5)) (RL (26,24)))) (RN (RN (RL (3,33)) (RL (10,8))) (RL (6,34))))))),RE)
theorem s29_W : TabsP true s29_R s29_T s29_t := ⟨cutsGoodT s29_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s29_D3 : BTree StP := BL []
theorem s29_I3 : LevelNT true s29_T 3 s29_D3 := levelEmpty
noncomputable def s29_G4x0:=[([w149,w30,w0,w2,w4],[2,31,12,4,3,13,8,15,16,17,60,63])]
noncomputable def s29_D4:=(BL s29_G4x0)
set_option maxHeartbeats 0 in theorem s29_C4x0 : K true s29_T s29_t 3 s29_D3 s29_G4x0 = true := rfl
theorem s29_I4 : LevelNT true s29_T 4 s29_D4 := (LL s29_B s29_W s29_I3 s29_C4x0)
noncomputable def s29_G5x0:=[([w92,w63,w5,w17,w1,w4],[2,1,14,12,6,26,22,5,40,21,13,39,18,8]),([w30,w0,w2,w166,w3,w4],[31,2,9,10,3,5,4,7,15,60,16,33,20,63,0]),([w79,w30,w0,w2,w3,w4],[2,31,8,9,11,18,4,7,21,26,15,16,63,60]),([w149,w5,w0,w2,w1,w4],[6,2,5,1,3,8,12,29,31,15,16,17,62,64,63,65,0]),([w5,w105,w2,w17,w3,w4],[4,7,6,12,3,5,15,10,60,14,33,41,20,59]),([w71,w72,w5,w0,w2,w4],[8,7,4,3,2,1,12,6,5,41,14,43,17,60,59]),([w30,w0,w2,w3,w168,w4],[13,8,2,9,11,18,4,21,7,26,15,35,16,60,63]),([w71,w30,w5,w0,w2,w4],[6,8,7,3,1,5,12,4,2,41,37,14,43,17,60,63]),([w102,w30,w0,w2,w3,w4],[12,31,10,3,2,13,4,5,15,9,45,16,38,33,30,59,60]),([w5,w17,w14,w61,w1,w4],[22,2,6,14,1,12,5,21,40,26,8,9,61,64]),([w63,w30,w0,w2,w51,w4],[6,3,1,13,12,4,24,8,5,15,2,16,38,17,14,59])]
noncomputable def s29_D5:=(BL s29_G5x0)
set_option maxHeartbeats 0 in theorem s29_C5x0 : K true s29_T s29_t 4 s29_D4 s29_G5x0 = true := rfl
theorem s29_I5 : LevelNT true s29_T 5 s29_D5 := (LL s29_B s29_W s29_I4 s29_C5x0)
noncomputable def s29_G6x0:=[([w5,w0,w2,w262,w17,w1,w4],[2,1,3,7,6,29,12,5,4,83,60,35,13,34,18,23,67,104]),([w5,w0,w2,w3,w171,w1,w4],[2,1,3,6,7,14,12,8,5,24,11,13,27,28,18,17,23,20,59,67,66]),([w104,w5,w0,w3,w61,w1,w4],[2,1,3,14,10,11,12,13,8,6,18,17,24,15,16,9,30,5,32,62]),([w92,w63,w5,w0,w2,w1,w4],[2,14,1,3,8,10,7,11,12,51,39,26,52,40,41,28,17,61,67,0]),([w5,w0,w17,w3,w61,w1,w4],[2,1,3,6,22,10,14,5,12,8,24,34,42,17,9,30,32,62,64,61,0]),([w63,w5,w0,w2,w51,w1,w4],[6,12,3,13,44,22,19,7,1,59,8,15,16,38,17,39,26,61,97,0]),([w63,w72,w5,w0,w2,w3,w4],[3,4,1,6,9,11,2,19,7,8,5,10,15,16,38,17,20,59,69]),([w41,w5,w0,w2,w3,w1,w4],[10,1,6,4,26,12,2,13,14,22,21,60,15,16,23,59,65]),([w5,w0,w2,w3,w271,w1,w4],[2,5,11,1,3,14,10,8,13,9,24,15,16,17,30,63,62,70,65]),([w63,w30,w5,w0,w2,w3,w4],[6,3,1,4,9,11,8,7,5,10,2,15,22,14,16,38,17,20,59,66,68,0])]
noncomputable def s29_G6x1:=[([w102,w5,w0,w2,w3,w1,w4],[13,2,10,1,3,9,6,5,66,59,49,45,15,16,38,32,30,62,65,0]),([w30,w5,w0,w2,w3,w61,w4],[6,3,1,4,9,13,10,8,25,12,2,15,22,24,14,11,16,54,5,17,7,66,59]),([w5,w0,w2,w166,w3,w1,w4],[6,2,7,1,3,5,29,12,10,64,15,16,32,23,20,66,62,61,63,65,0]),([w72,w5,w0,w2,w17,w3,w4],[4,7,3,1,9,2,10,5,6,60,34,14,13,43,33,20,59,74,69,0]),([w104,w30,w5,w0,w2,w3,w4],[7,3,1,4,10,9,13,5,60,6,2,15,46,14,16,33,20,59,68]),([w5,w0,w2,w14,w61,w1,w4],[2,14,1,3,8,7,11,10,12,27,28,17,9,30,20,61,64,62,0])]
noncomputable def s29_G6x2:=[([w5,w2,w17,w3,w14,w1,w4],[4,1,3,9,29,5,7,6,11,25,2,19,32,28,64,62,61,0]),([w5,w0,w242,w2,w3,w1,w4],[2,7,1,3,8,5,6,19,12,4,52,34,42,17,23,20,67,59,62,64]),([w30,w5,w0,w2,w17,w3,w4],[7,3,1,4,9,6,5,60,2,37,14,13,43,10,33,20,59,72,68,0]),([w92,w5,w2,w17,w3,w1,w4],[4,1,3,10,29,5,9,6,11,60,13,7,34,42,32,28,30,61,0]),([w5,w0,w2,w259,w3,w1,w4],[6,4,10,1,3,11,9,2,5,60,14,27,28,51,32,30,59,67,62]),([w71,w5,w0,w2,w1,w4],[29,11,8,12,3,4,5,1,6,73,76,2,67,61,59,66,62,64,0]),([w104,w72,w5,w0,w2,w3,w4],[7,3,4,2,10,1,9,5,13,60,6,15,14,16,33,20,63,69]),([w63,w5,w0,w17,w3,w1,w4],[2,1,3,6,19,7,12,5,22,4,18,10,32,34,42,17,23,20,62,61,0]),([w71,w5,w0,w2,w3,w1,w4],[6,2,8,1,3,19,11,9,5,25,7,4,27,28,17,59,65]),([w72,w5,w0,w2,w3,w61,w4],[4,3,2,1,13,9,10,6,25,12,8,15,24,14,11,16,54,5,17,7]),([w227,w5,w0,w2,w3,w1,w4],[2,7,14,5,1,3,8,10,12,13,6,24,15,16,17,23,20,59,65])]
noncomputable def s29_G6x3:=[([w56,w30,w0,w2,w3,w4],[59,5,7,60,2,9,4,37,8,11,10,3,36,15,68,0]),([w30,w0,w2,w3,w51,w4],[59,60,5,1,9,6,11,24,8,4,3,15,2,72,95,0]),([w0,w129,w2,w3,w1,w4],[31,7,19,8,1,3,9,11,21,10,66,18,103,47,64,39,102,59,63,61]),([w5,w0,w2,w3,w168,w1,w4],[5,2,13,1,7,18,21,29,26,12,59,64,57,15,16,23,66,65,61,63,0]),([w103,w5,w0,w2,w3,w1,w4],[6,2,7,14,1,3,11,10,12,85,8,24,27,18,23,59,63,65]),([w79,w5,w0,w2,w3,w1,w4],[6,22,2,1,11,18,7,49,21,26,12,59,60,15,16,23,65,63,0]),([w5,w0,w2,w136,w1,w4],[60,21,18,11,1,9,4,3,19,47,25,62,105,35,59,63,94])]
noncomputable def s29_G6x4:=[([w5,w0,w2,w3,w272,w1,w4],[6,22,4,1,9,10,13,14,40,60,62,36,11,15,16,17,61,65,63]),([w30,w0,w2,w21,w3,w4],[59,60,7,18,31,2,9,4,11,8,10,3,15,36,46,108,0]),([w30,w5,w0,w2,w3,w14,w4],[8,3,1,4,9,11,5,25,7,18,60,2,27,46,14,6,50,17,59]),([w71,w5,w0,w2,w17,w1,w4],[1,2,3,7,12,29,6,5,4,73,35,11,34,8,60,61,67]),([w5,w0,w2,w3,w136,w1,w4],[4,11,8,19,1,9,3,13,18,25,2,35,15,16,17,64]),([w122,w5,w2,w3,w14,w1,w4],[4,1,25,2,7,9,8,11,18,3,5,45,13,27,28,14,17,60]),([w70,w5,w0,w2,w3,w1,w4],[5,9,4,11,1,21,10,13,14,40,60,59,31,36,15,16,65]),([w5,w0,w105,w2,w3,w4],[59,8,7,5,10,4,15,1,9,60,98,27,63,0]),([w72,w5,w0,w2,w3,w14,w4],[4,8,3,2,1,9,7,5,25,11,18,60,27,14,6,50,17]),([w5,w0,w2,w3,w269,w1,w4],[6,4,8,1,7,2,11,18,14,21,26,12,60,27,28,23,63,65,70])]
noncomputable def s29_D6:=(BN (BN (BL s29_G6x0) (BN (BL s29_G6x1) (BL s29_G6x2))) (BN (BL s29_G6x3) (BL s29_G6x4)))
set_option maxHeartbeats 0 in theorem s29_C6x0 : K true s29_T s29_t 5 s29_D5 s29_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s29_C6x1 : K true s29_T s29_t 5 s29_D5 s29_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem s29_C6x2 : K true s29_T s29_t 5 s29_D5 s29_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem s29_C6x3 : K true s29_T s29_t 5 s29_D5 s29_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem s29_C6x4 : K true s29_T s29_t 5 s29_D5 s29_G6x4 = true := rfl
theorem s29_I6 : LevelNT true s29_T 6 s29_D6 := (LN (LN (LL s29_B s29_W s29_I5 s29_C6x0) (LN (LL s29_B s29_W s29_I5 s29_C6x1) (LL s29_B s29_W s29_I5 s29_C6x2))) (LN (LL s29_B s29_W s29_I5 s29_C6x3) (LL s29_B s29_W s29_I5 s29_C6x4)))
noncomputable def s29_G7x0:=[([w5,w0,w2,w3,w61,w1,w4],[2,6,1,3,14,44,22,12,13,61,90,88,8,10,89,11,62,59,66,64,0]),([w104,w5,w0,w2,w3,w1,w4],[62,2,10,1,48,81,4,5,13,79,19,60,7,80,6,53,9,59,71,61,0]),([w63,w5,w0,w2,w3,w1,w4],[62,2,6,1,7,3,93,4,8,11,91,61,10,22,19,92,66,59,64,0]),([w5,w0,w2,w17,w3,w1,w4],[4,7,1,19,5,6,9,110,10,71,60,109,2,37,62,35,61,59,0])]
noncomputable def s29_G7x1:=[([w122,w5,w0,w2,w3,w1,w4],[60,7,21,18,4,19,1,9,6,77,78,55,10,39,71,2,53,62,63,61,0]),([w92,w5,w0,w2,w3,w1,w4],[60,5,10,4,12,3,11,2,1,21,86,61,56,18,58,7,87,70,63,62,0]),([w5,w0,w2,w3,w14,w1,w4],[2,5,12,48,19,7,18,84,82,61,4,75,11,60,9,8,1,59,62,0]),([w5,w127,w0,w2,w3,w1,w4],[60,7,21,18,4,1,9,11,3,19,107,47,62,39,59,6,5,35,25,61,63,106,0]),([w30,w5,w0,w2,w3,w4],[59,13,8,1,7,9,4,5,10,6,11,99,60,2,15,24,72,63,0]),([w5,w0,w2,w3,w51,w1,w4],[59,60,5,13,44,12,6,8,1,61,19,96,45,62,63,0]),([w232,w5,w0,w2,w3,w1,w4],[59,60,10,11,8,6,1,9,18,4,3,2,36,14,62,25,61,63,65,0]),([w5,w0,w2,w21,w3,w1,w4],[59,60,7,13,8,1,9,48,18,2,6,10,100,49,62,61,63,0]),([w5,w0,w7,w2,w3,w1,w4],[59,60,5,7,13,22,10,12,1,4,3,36,14,37,11,112,9,64,62,61,63,0]),([w56,w5,w0,w2,w3,w1,w4],[59,8,7,64,5,2,37,12,3,29,11,10,1,4,111,9,66,62,61,63,0]),([w72,w5,w0,w2,w3,w4],[63,2,13,5,7,8,1,9,60,4,6,19,11,59,69,10,74,0])]
noncomputable def s29_D7:=(BN (BL s29_G7x0) (BL s29_G7x1))
set_option maxHeartbeats 0 in theorem s29_C7x0 : K true s29_T s29_t 6 s29_D6 s29_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem s29_C7x1 : K true s29_T s29_t 6 s29_D6 s29_G7x1 = true := rfl
theorem s29_I7 : LevelNT true s29_T 7 s29_D7 := (LN (LL s29_B s29_W s29_I6 s29_C7x0) (LL s29_B s29_W s29_I6 s29_C7x1))
noncomputable def s29_G8x0:=[([w5,w0,w2,w3,w1,w4],[2,101,6,8,44,1,70,5,11,7,4,3,59,19,9,61,65,0])]
noncomputable def s29_D8:=(BL s29_G8x0)
set_option maxHeartbeats 0 in theorem s29_C8x0 : K true s29_T s29_t 7 s29_D7 s29_G8x0 = true := rfl
theorem s29_I8 : LevelNT true s29_T 8 s29_D8 := (LL s29_B s29_W s29_I7 s29_C8x0)
theorem s29_L : LowN true s29_R s29_T 9 := lowSearchT s29_B s29_I8 47 (rfl)
def s30_T : Nat := 0xeee8eee8eee8eae8eee8eee8eee8eae8
def s30_R : List Nat := [0,1,2,3,4,5]
def s30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,10,26),(5,10,42)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := rfl
def s30_Z : List SliceD := [(0xffffffff00000000ffffffff,7,[0,1,2,3,4])]
theorem s30_Y : ∀ s ∈ s30_Z, SliceN true s30_R s30_T s := by
  unfold s30_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s30_B s7_B s7_L rfl,by simp⟩
def s30_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s30_t : Tabs := (1,0,s30_C.map (mkCut true s30_Z),RE,RE)
theorem s30_W : TabsP true s30_R s30_T s30_t := ⟨cutsGoodT s30_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s30_D6 : BTree StP := BL []
theorem s30_I6 : LevelNT true s30_T 6 s30_D6 := levelEmpty
noncomputable def s30_G7x0:=[([w5,w0,w2,w3,w1,w4],[1])]
noncomputable def s30_D7:=(BL s30_G7x0)
set_option maxHeartbeats 0 in theorem s30_C7x0 : K true s30_T s30_t 6 s30_D6 s30_G7x0 = true := rfl
theorem s30_I7 : LevelNT true s30_T 7 s30_D7 := (LL s30_B s30_W s30_I6 s30_C7x0)
theorem s30_L : LowN true s30_R s30_T 8 := lowSearchT s30_B s30_I7 47 (rfl)
def s31_T : Nat := 0xfefefeeefefefeaafefefeeefefefeaa
def s31_R : List Nat := [0,1,2,3,4,5]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,2,10),(4,2,18),(5,2,34)]
theorem s31_B : baseOK s31_T s31_R s31_E = true := rfl
def s31_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,5,[0,1,3,2,5])]
theorem s31_Y : ∀ s ∈ s31_Z, SliceN true s31_R s31_T s := by
  unfold s31_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s31_B s27_B s27_L rfl,by simp⟩
def s31_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s31_t : Tabs := (1,0,s31_C.map (mkCut true s31_Z),RE,RE)
theorem s31_W : TabsP true s31_R s31_T s31_t := ⟨cutsGoodT s31_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s31_D4 : BTree StP := BL []
theorem s31_I4 : LevelNT true s31_T 4 s31_D4 := levelEmpty
noncomputable def s31_G5x0:=[([w5,w0,w2,w3,w1,w4],[1])]
noncomputable def s31_D5:=(BL s31_G5x0)
set_option maxHeartbeats 0 in theorem s31_C5x0 : K true s31_T s31_t 4 s31_D4 s31_G5x0 = true := rfl
theorem s31_I5 : LevelNT true s31_T 5 s31_D5 := (LL s31_B s31_W s31_I4 s31_C5x0)
theorem s31_L : LowN true s31_R s31_T 6 := lowSearchT s31_B s31_I5 47 (rfl)
def s32_T : Nat := 0xeeeaeee0eeeaeee0eeeaeee0eeeaeee0
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,1,17)]
theorem s32_B : baseOK s32_T s32_R s32_E = true := rfl
def s32_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,3,1,4])]
theorem s32_Y : ∀ s ∈ s32_Z, SliceN true s32_R s32_T s := by
  unfold s32_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s32_B s13_B s13_L rfl,by simp⟩
def s32_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s32_t : Tabs := (1,0,s32_C.map (mkCut true s32_Z),RE,RE)
theorem s32_W : TabsP true s32_R s32_T s32_t := ⟨cutsGoodT s32_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s32_D3 : BTree StP := BL []
theorem s32_I3 : LevelNT true s32_T 3 s32_D3 := levelEmpty
noncomputable def s32_G4x0:=[([w5,w0,w2,w3,w1],[1])]
noncomputable def s32_D4:=(BL s32_G4x0)
set_option maxHeartbeats 0 in theorem s32_C4x0 : K true s32_T s32_t 3 s32_D3 s32_G4x0 = true := rfl
theorem s32_I4 : LevelNT true s32_T 4 s32_D4 := (LL s32_B s32_W s32_I3 s32_C4x0)
theorem s32_L : LowN true s32_R s32_T 5 := lowSearchT s32_B s32_I4 48 (rfl)
def stop_T : Nat := 0xffffffffffffffc0ffeeff00e0e00000
def stop_R : List Nat := [0,1,2,3,4,5,6]
def stop_E : List (Nat × Nat × Nat) := [(0,20,21),(1,20,22),(2,17,21),(3,32,40),(4,5,21),(5,8,40),(6,6,70)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0x55555555555555555555555555555555,9,[6,5,4,1,2,3]),(0xff00ff00ff00ff00ff00ff00ff00ff,9,[4,6,5,2,1,0]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,9,[4,6,3,5,1,0]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,9,[6,4,5,3,2,1]),(0xffffffff00000000ffffffff,8,[6,4,2,3,1,0]),(0x33333333333333333333333333333333,9,[4,6,5,3,0,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,8,[6,5,3,4,0,1]),(0x44444444444444444444444444444444,7,[6,4,5,3,2]),(0xff00ff0000000000ff00ff,7,[4,6,2,1,0]),(0x202000002020000020200000202,4,[3,5,6]),(0xf0f0f0f000000000f0f0f0f0,6,[4,6,1,3,0]),(0x808000008080000080800000808,4,[3,5,6]),(0xffff0000ffff0000ffff0000ffff0000,6,[6,5,2,0,1,3]),(0xffff0000ffff0000,5,[5,2,0,1,3])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) stop_B s4_B s4_L rfl,mkSlice (w:=0) stop_B s14_B s14_L rfl,mkSlice (w:=4) stop_B s15_B s15_L rfl,mkSlice (w:=1) stop_B s22_B s22_L rfl,mkSlice (w:=0) stop_B s23_B s23_L rfl,mkSlice (w:=0) stop_B s29_B s29_L rfl,mkSlice (w:=0) stop_B s30_B s30_L rfl,mkSlice (w:=2) stop_B s17_B s17_L rfl,mkSlice (w:=0) stop_B s8_B s8_L rfl,mkSlice (w:=1) stop_B s1_B s1_L rfl,mkSlice (w:=4) stop_B s12_B s12_L rfl,mkSlice (w:=3) stop_B s1_B s1_L rfl,mkSlice (w:=16) stop_B s31_B s31_L rfl,mkSlice (w:=16) stop_B s32_B s32_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RL (13,[])) (RL (1,[(3,2,3)]))) (RL (3,[(1,0,2),(2,0,2)]))) (RN (RL (0,[(3,1,2),(1,5,6)])) (RL (0,[(1,0,2),(2,0,2)])))) (RN (RN (RN (RL (0,[(1,0,1),(3,5,6)])) (RL (0,[(3,1,2),(1,0,2)]))) (RL (2,[(2,0,1),(3,0,1)]))) (RN (RL (1,[(0,0,1),(1,2,6)])) (RL (3,[(1,1,2),(2,0,6)]))))) (RN (RN (RN (RN (RL (3,[(1,0,2),(3,3,6)])) (RL (1,[(3,2,3),(1,0,1)]))) (RL (2,[(2,1,3)]))) (RN (RL (0,[(1,0,2),(3,1,6)])) (RL (1,[(1,0,2),(3,1,6)])))) (RN (RN (RN (RL (7,[(1,0,2),(3,3,5)])) (RL (0,[(1,1,2),(2,0,6)]))) (RL (1,[(1,0,1),(3,0,1)]))) (RN (RL (4,[(0,0,1),(1,3,6)])) (RL (1,[(1,0,2),(1,1,2)])))))) (RN (RN (RN (RN (RN (RL (8,[])) (RL (0,[(3,1,4),(1,0,2)]))) (RL (5,[(2,1,2)]))) (RN (RL (3,[(2,0,1),(1,2,6)])) (RL (1,[(3,2,3),(3,0,1)])))) (RN (RN (RN (RL (4,[(0,0,1)])) (RL (2,[(2,0,3),(1,1,6)]))) (RL (1,[(2,0,1),(1,2,6)]))) (RN (RL (0,[(2,0,2),(1,1,6),(3,5,7)])) (RL (2,[(1,0,3),(0,1,6)]))))) (RN (RN (RN (RN (RL (7,[])) (RL (3,[(3,2,4)]))) (RL (0,[(2,0,1),(1,2,6)]))) (RN (RL (1,[(2,0,2)])) (RL (3,[(1,1,2),(1,0,6),(3,3,7)])))) (RN (RN (RL (3,[])) (RL (1,[(1,1,2),(0,0,6)]))) (RN (RL (0,[(1,0,1),(3,2,6)])) (RL (3,[(1,1,2),(1,0,1)]))))))) (RN (RN (RN (RN (RN (RN (RL (11,[])) (RL (1,[(1,0,1),(1,2,3)]))) (RL (3,[(2,0,2)]))) (RN (RL (4,[(1,0,1),(0,2,6)])) (RL (2,[(1,0,3),(0,1,6),(1,2,7)])))) (RN (RN (RN (RL (6,[(1,0,1)])) (RL (1,[(2,0,2),(2,1,6)]))) (RL (2,[(2,0,1)]))) (RN (RL (2,[(1,0,1),(3,4,6)])) (RL (3,[(1,1,2),(0,0,6),(1,3,7)]))))) (RN (RN (RN (RN (RL (4,[(1,0,1)])) (RL (2,[(0,0,1),(1,2,6)]))) (RL (0,[(1,0,2)]))) (RN (RL (2,[(1,0,1),(3,3,6)])) (RL (2,[(1,0,3),(1,1,6),(3,2,7)])))) (RN (RN (RL (0,[(1,1,2),(1,0,1)])) (RL (1,[(2,0,1)]))) (RN (RL (1,[(2,1,2),(1,0,6)])) (RL (1,[(1,0,2)])))))) (RN (RN (RN (RN (RN (RL (2,[])) (RL (1,[(1,0,1),(0,0,1)]))) (RL (4,[(1,0,1),(3,4,6)]))) (RN (RL (4,[(1,1,3)])) (RL (0,[(1,1,2),(3,0,6)])))) (RN (RN (RN (RL (5,[(1,1,2)])) (RL (2,[(2,0,3),(1,2,6),(1,0,1)]))) (RL (3,[(2,0,1),(1,0,2)]))) (RN (RL (1,[(2,0,1),(1,0,2)])) (RL (3,[(1,1,2),(0,0,6)]))))) (RN (RN (RN (RN (RL (6,[(1,0,1),(3,2,6)])) (RL (0,[(0,0,2)]))) (RL (0,[(2,0,2)]))) (RN (RL (0,[(0,0,2),(1,1,6)])) (RL (3,[(1,1,2),(1,0,6)])))) (RN (RN (RL (7,[(1,0,2)])) (RL (3,[(1,0,1),(1,0,2)]))) (RN (RL (2,[(1,1,3),(3,0,6)])) (RL (2,[(0,0,1)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (9,[])) (RL (0,[(3,1,4)]))) (RL (0,[(1,0,1),(2,0,1)]))) (RN (RL (1,[(1,0,2),(1,1,6)])) (RL (3,[(1,0,1),(2,0,1)])))) (RN (RN (RN (RL (5,[(1,1,2),(3,3,6)])) (RL (0,[(3,1,2)]))) (RL (1,[(2,0,1),(3,0,1)]))) (RN (RL (2,[(0,0,1),(1,3,6),(1,0,1)])) (RL (0,[(1,1,2),(0,0,6),(1,5,7)]))))) (RN (RN (RN (RN (RL (4,[])) (RL (2,[(0,0,1),(1,2,6),(1,0,1)]))) (RL (5,[(1,0,1)]))) (RN (RL (3,[(1,0,1),(3,2,6)])) (RL (4,[(1,0,1),(3,3,6)])))) (RN (RN (RL (4,[(3,0,1)])) (RL (3,[(1,0,2)]))) (RN (RL (1,[(1,0,1)])) (RL (0,[(1,1,2)])))))) (RN (RN (RN (RN (RN (RL (10,[])) (RL (0,[(1,1,2),(1,0,2)]))) (RL (2,[(1,0,1)]))) (RN (RL (2,[(2,0,3),(1,2,6)])) (RL (2,[(1,0,3),(3,1,6)])))) (RN (RN (RN (RL (3,[(1,1,2),(1,0,2)])) (RL (0,[(3,1,2),(1,0,6)]))) (RL (2,[(3,0,1)]))) (RN (RL (3,[(2,0,1),(1,2,6),(3,3,7)])) (RL (0,[(1,1,2),(0,0,6)]))))) (RN (RN (RN (RN (RL (6,[])) (RL (0,[(3,1,4),(2,0,2)]))) (RL (0,[(1,0,1)]))) (RN (RL (1,[(3,0,1),(1,2,3)])) (RL (0,[(1,1,2),(1,0,6)])))) (RN (RN (RL (3,[(1,0,1)])) (RL (3,[(1,0,2),(3,1,6)]))) (RN (RL (0,[(1,0,2),(0,4,6),(1,1,7)])) (RL (1,[(1,0,1),(1,0,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (12,[])) (RL (0,[(3,1,4),(1,0,2),(3,6,7)]))) (RL (0,[(2,0,1)]))) (RN (RL (0,[(2,0,2),(1,1,6)])) (RL (1,[(1,0,2),(2,1,6)])))) (RN (RN (RN (RL (4,[(2,0,1)])) (RL (1,[(2,0,2),(1,1,6)]))) (RL (0,[(3,0,2)]))) (RN (RL (1,[])) (RL (3,[(1,1,2)]))))) (RN (RN (RN (RN (RL (2,[(1,1,3),(3,2,6)])) (RL (0,[(0,0,2),(1,5,6)]))) (RL (3,[(2,0,2),(1,1,6)]))) (RN (RL (1,[(1,0,1),(3,2,6)])) (RL (0,[(1,1,2),(1,0,6),(3,5,7)])))) (RN (RN (RL (0,[])) (RL (5,[(1,0,1),(3,2,6)]))) (RN (RL (1,[(1,0,1),(0,3,6)])) (RL (2,[(1,0,3),(2,0,1)])))))) (RN (RN (RN (RN (RN (RL (5,[])) (RL (2,[(0,0,1),(1,0,1)]))) (RL (1,[(1,0,1),(3,4,6)]))) (RN (RL (1,[(2,0,2),(1,0,1)])) (RL (3,[(1,1,2),(3,0,6)])))) (RN (RN (RN (RL (1,[(0,0,1)])) (RL (0,[(3,1,2),(1,5,6),(1,0,2)]))) (RL (2,[(0,0,1),(1,0,1),(3,6,7)]))) (RN (RL (8,[(2,0,1)])) (RL (1,[(1,0,2),(1,1,2),(0,6,7)]))))) (RN (RN (RN (RN (RL (8,[(3,0,1)])) (RL (2,[(2,0,3),(1,0,1)]))) (RL (3,[(2,0,1)]))) (RN (RL (2,[(0,0,1),(1,3,6)])) (RL (1,[(1,0,2),(0,1,6)])))) (RN (RN (RL (1,[(3,0,1)])) (RL (2,[(1,0,1),(3,0,1)]))) (RN (RL (0,[(1,0,2),(0,4,6)])) (RL (5,[(3,2,5)])))))))))
def stop_t : Tabs := (153,72,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RL (21,20)) (RL (71,69))) (RL (21,69))) (RN (RL (22,18)) (RL (84,68)))) (RN (RN (RL (96,64)) (RL (98,66))) (RN (RL (29,28)) (RL (97,65))))) (RN (RN (RN (RN (RL (22,20)) (RL (82,66))) (RL (81,65))) (RN (RL (70,6)) (RL (70,14)))) (RN (RN (RL (40,8)) (RL (42,10))) (RN (RL (49,17)) (RL (56,32)))))) (RN (RN (RN (RN (RN (RL (70,68)) (RL (22,6))) (RL (42,34))) (RN (RL (49,33)) (RL (70,38)))) (RN (RN (RL (49,48)) (RL (56,52))) (RN (RL (96,68)) (RL (100,68))))) (RN (RN (RN (RN (RL (40,32)) (RL (40,0))) (RL (98,34))) (RN (RL (22,7)) (RL (40,24)))) (RN (RN (RL (96,32)) (RL (112,32))) (RN (RL (21,13)) (RL (72,0))))))) (RN (RN (RN (RN (RN (RN (RL (76,68)) (RL (29,37))) (RL (96,48))) (RN (RL (96,33)) (RL (72,24)))) (RN (RN (RL (21,5)) (RL (29,13))) (RN (RL (112,48)) (RL (88,24))))) (RN (RN (RN (RN (RL (50,48)) (RL (80,66))) (RL (80,48))) (RN (RL (22,28)) (RL (56,28)))) (RN (RN (RL (80,64)) (RL (30,28))) (RN (RL (60,28)) (RL (40,48)))))) (RN (RN (RN (RN (RN (RL (70,66)) (RL (80,52))) (RL (72,8))) (RN (RL (40,12)) (RL (80,32)))) (RN (RN (RL (21,17)) (RL (84,20))) (RN (RL (29,25)) (RL (88,25))))) (RN (RN (RN (RN (RL (70,69)) (RL (49,25))) (RL (49,37))) (RN (RL (50,34)) (RL (80,17)))) (RN (RN (RL (80,16)) (RL (80,0))) (RN (RL (56,48)) (RL (72,9)))))))),RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D5 : BTree StP := BL []
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := levelEmpty
noncomputable def stop_G6x0:=[([w31,w5,w0,w2,w1,w18,w6],[1,7,4,13,12,5,10,38,3,2,11,19,8,23,18,6,20,52,9]),([w31,w5,w0,w2,w1,w297,w6],[1,7,4,13,12,5,10,38,3,2,11,8,23,18,6,20,52,77,73]),([w68,w93,w5,w0,w2,w4,w6],[1,5,12,7,13,4,3,10,2,19,11,15,23,16,8,18,6,20,9]),([w209,w5,w0,w2,w3,w4,w6],[7,33,1,5,17,9,11,6,15,2,32,73,21,8,25,22,3,27,86,79]),([w199,w5,w0,w2,w64,w1,w6],[13,12,31,16,1,5,7,24,4,15,11,6,20,8,18,3,2]),([w5,w0,w2,w64,w1,w34,w6],[1,5,17,7,24,21,31,9,11,6,4,13,8,18,3,20,53,34]),([w69,w5,w0,w3,w1,w90,w6],[11,7,14,54,5,17,16,40,13,2,25,3,8,12,18,22,43,4,75]),([w93,w5,w0,w2,w4,w6,w11],[1,7,4,13,5,2,12,10,24,16,11,6,8,56,3,20,9,15])]
noncomputable def stop_D6:=(BL stop_G6x0)
set_option maxHeartbeats 0 in theorem stop_C6x0 : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := rfl
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LL stop_B stop_W stop_I5 stop_C6x0)
noncomputable def stop_G7x0:=[([w5,w0,w2,w64,w4,w6,w11],[74,2,9,5,7,17,13,1,16,31,34,19,11,4,75,8,12,224,20,223]),([w5,w0,w2,w3,w18,w6,w11],[74,73,2,5,13,17,7,1,38,28,50,10,75,29,8,25,11,23,20,42,19,122]),([w69,w5,w0,w23,w3,w1,w4,w6],[11,12,7,5,14,16,2,25,40,6,15,3,4,8,18,22,13,76,74,79,0]),([w5,w0,w2,w3,w1,w18,w6,w8],[1,5,17,10,7,38,9,11,3,4,2,6,73,8,25,23,18,22,52,21,78,192,74,0]),([w69,w155,w5,w2,w3,w1,w4,w6],[12,7,5,1,14,16,2,39,6,11,4,13,76,8,3,25,37,56,20,74,123]),([w5,w0,w2,w266,w1,w4,w6,w8],[1,5,17,7,14,31,11,6,15,9,4,3,2,8,18,27,19,38,13,21,77]),([w31,w5,w0,w2,w22,w1,w4,w6],[1,7,4,13,5,12,10,15,3,2,11,19,88,8,23,18,6,20,14,34,9,97,81,90,84,87,0]),([w197,w69,w5,w0,w3,w1,w4,w6],[1,7,40,15,5,2,11,14,6,16,17,4,3,29,8,25,18,22,43,79,0]),([w93,w5,w0,w2,w1,w4,w97,w6],[1,5,12,10,16,4,9,3,15,11,19,6,7,2,8,23,18,27,13,124]),([w5,w0,w2,w1,w19,w4,w117,w6],[1,5,17,10,21,35,13,28,36,19,25,6,32,8,23,11,18,3,20,33,72,29,15,82])]
noncomputable def stop_G7x1:=[([w5,w0,w2,w3,w55,w9,w6,w8],[1,5,17,7,10,38,11,6,9,19,4,2,3,8,25,18,22,32,66,55,14,21,78,76]),([w69,w5,w0,w2,w3,w1,w6,w8],[11,6,9,2,14,4,12,15,13,7,25,3,19,73,5,8,18,22,16,78,116]),([w5,w0,w3,w1,w4,w90,w6,w11],[1,5,7,17,54,14,16,75,2,28,8,37,3,43,40,27,4,107,74,134,79,0]),([w201,w31,w5,w0,w2,w1,w4,w6],[1,5,12,9,4,36,30,3,15,11,10,14,62,8,23,18,6,50,74,81,89,76]),([w101,w31,w5,w0,w2,w1,w4,w6],[1,5,12,9,4,26,7,30,3,15,11,10,76,14,2,8,23,18,6,81,89]),([w5,w0,w2,w3,w55,w4,w6,w33],[1,5,17,7,33,14,9,10,11,15,6,2,8,25,23,22,3,40,27,32,42,13,21,75,73,0]),([w120,w101,w5,w0,w2,w3,w4,w6],[11,6,4,7,12,9,14,15,25,5,2,3,73,31,10,16,8,18,22,27,74,0]),([w151,w5,w0,w2,w1,w4,w6,w8],[7,1,5,17,14,42,9,15,11,3,2,4,6,25,22,73,8,18,27,16,77]),([w60,w93,w5,w0,w2,w1,w4,w6],[2,1,5,12,13,4,3,9,19,16,10,126,15,73,6,20,48,125,0]),([w60,w31,w5,w0,w2,w1,w4,w6],[2,1,5,12,9,4,3,13,10,26,11,19,14,15,73,8,23,60,6,20,47,81,89]),([w214,w31,w5,w0,w2,w1,w4,w6],[1,5,12,13,15,4,11,6,10,26,7,2,3,30,14,61,8,23,18,9,76,84,87,77,0]),([w120,w31,w5,w0,w2,w1,w4,w6],[11,6,4,12,13,2,14,15,1,5,19,3,9,10,30,58,8,18,20,73,106])]
noncomputable def stop_G7x2:=[([w5,w0,w2,w19,w4,w6,w11],[74,73,2,5,13,17,7,1,34,28,50,10,75,29,8,25,11,23,20,42,19,210]),([w5,w0,w3,w1,w4,w298,w6,w11],[1,5,7,13,17,29,16,14,75,43,8,37,3,6,2,10,68,74,204]),([w31,w5,w0,w2,w1,w4,w6,w11],[1,7,4,13,5,12,2,14,26,30,3,11,8,37,60,6,34,10,9,15,97,76,81,90,87,84]),([w31,w5,w0,w2,w1,w4,w6,w33],[1,5,12,7,14,15,9,4,30,3,11,19,6,2,8,18,10,13,128,97,76,81,90,87,84]),([w31,w5,w0,w2,w1,w9,w6,w8],[1,5,12,4,3,7,24,9,38,11,2,30,29,8,19,57,18,10,52,55,51,36,73,0]),([w198,w5,w0,w2,w1,w19,w4,w6],[1,28,36,5,10,21,17,29,25,35,9,32,13,8,23,18,3,6,40,27,33,71,74,75,73,82]),([w5,w0,w2,w1,w4,w37,w6],[73,3,13,7,1,12,21,10,187,6,24,36,171,46,29,17,45,129,28,42,33,51,186,75])]
noncomputable def stop_G7x3:=[([w31,w5,w0,w2,w264,w1,w4,w6],[1,4,13,12,5,15,3,58,11,30,7,14,62,2,8,37,18,6,10,76]),([w31,w5,w0,w2,w55,w1,w4,w6],[1,7,4,13,5,15,12,10,11,6,26,2,3,73,8,23,18,20,14,55,9,77,84,87,0]),([w196,w31,w5,w0,w2,w1,w6,w8],[1,3,4,12,5,14,10,11,77,57,9,8,18,15]),([w121,w31,w5,w0,w2,w1,w6,w8],[1,3,4,12,5,14,10,77,11,57,9,8,18,15]),([w193,w5,w0,w2,w64,w1,w4,w6],[11,12,31,9,4,5,24,13,3,1,21,16,8,18,6,20,2,63,34,73]),([w217,w5,w0,w2,w64,w1,w4,w6],[1,4,31,13,12,5,3,9,24,11,16,2,21,8,7,64,6,20,63,36,74,105,112]),([w100,w60,w5,w0,w3,w4,w6,w11],[1,2,5,7,4,9,12,13,75,10,14,16,20,8,23]),([w68,w5,w0,w2,w3,w4,w97,w6],[3,7,1,17,10,15,9,14,6,11,4,2,73,23,8,25,18,22,27,76,75,0])]
noncomputable def stop_G7x4:=[([w151,w5,w0,w2,w1,w4,w6],[73,2,3,41,25,28,42,17,16,24,13,181,7,6,46,39,179,1,36,75,180,178]),([w5,w0,w2,w1,w19,w4,w6,w8],[1,5,17,10,7,15,9,11,3,4,2,6,73,8,23,25,18,22,27,34,21,74,96,88]),([w68,w31,w5,w0,w2,w1,w4,w6],[1,3,4,30,12,7,9,5,14,15,11,73,10,26,2,8,37,18,6,47,89,81]),([w93,w5,w0,w2,w1,w4,w6],[1,5,12,10,13,16,4,24,39,11,6,41,126,30,3,88,44,125,80,85,86,79,73,0]),([w5,w0,w2,w3,w4,w97,w6,w11],[1,5,17,7,16,10,24,11,6,2,4,9,14,8,25,56,22,3,27,73,15,0]),([w5,w0,w2,w64,w1,w4,w6,w327],[1,5,17,24,13,31,11,16,6,4,9,8,64,3,20,2,53,36,21,74,110,73,111,0]),([w5,w0,w2,w3,w4,w296,w6,w11],[1,5,17,7,13,2,75,9,12,16,4,10,8,11,23,20,74]),([w5,w0,w2,w3,w4,w18,w6,w11],[1,5,17,7,2,34,10,33,11,19,75,8,12,23,74,122]),([w31,w5,w0,w2,w1,w281,w4,w6],[1,5,12,13,15,4,14,9,3,36,11,19,6,61,8,18,20,10,97,76,74,81,90,87,84]),([w5,w0,w2,w267,w64,w1,w4,w6],[1,5,17,24,13,7,21,31,11,6,4,9,74,8,18,3,20,2,16,53,34,117,105,75,110,0]),([w210,w5,w0,w2,w3,w4,w6],[74,73,2,5,13,17,7,1,34,42,28,50,19,75,29,8,25,11,20,160,100])]
noncomputable def stop_D7:=(BN (BN (BL stop_G7x0) (BL stop_G7x1)) (BN (BN (BL stop_G7x2) (BL stop_G7x3)) (BL stop_G7x4)))
set_option maxHeartbeats 0 in theorem stop_C7x0 : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x1 : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x2 : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x3 : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x4 : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := rfl
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LL stop_B stop_W stop_I6 stop_C7x0) (LL stop_B stop_W stop_I6 stop_C7x1)) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x2) (LL stop_B stop_W stop_I6 stop_C7x3)) (LL stop_B stop_W stop_I6 stop_C7x4)))
noncomputable def stop_G8x0:=[([w68,w5,w0,w2,w3,w4,w9,w6],[74,73,2,5,21,30,1,17,15,127,24,19,12,75,10,8,7,11,14,196,76]),([w69,w5,w0,w2,w3,w1,w4,w6],[11,6,12,7,19,15,13,3,2,14,4,1,16,116,114,115,83,35,24,39,32,76,74,113,45,85,0]),([w101,w5,w0,w2,w3,w1,w4,w6],[73,88,3,4,9,2,166,39,35,6,135,67,16,14,1,12,10,41,85,80,133]),([w5,w0,w2,w1,w19,w4,w6],[74,21,10,1,5,17,13,7,9,28,19,36,96,3,129,15,212,75,8,20,33,211,73,0]),([w100,w60,w5,w0,w3,w1,w4,w6],[74,2,5,13,1,7,9,4,28,10,16,3,92,173,214,20,14,8,31,40,75,0]),([w5,w0,w2,w3,w1,w4,w6,w8,w33],[1,5,17,7,14,15,9,11,3,4,2,19,6,73,8,25,18,22,27,10,16,103,98,94,95,91,78,106,77,0]),([w68,w5,w0,w2,w3,w1,w4,w6,w8],[3,4,7,1,12,9,73,2,14,11,15,74,10,26,8,25,37,18,22,6,27,47,21,99,94,75,127,0]),([w5,w0,w2,w3,w1,w4,w6,w324],[74,32,5,2,1,17,13,14,9,19,16,11,220,3,4,83,75,8,12,20,221,222]),([w5,w0,w2,w3,w4,w9,w6,w11],[73,3,2,4,1,19,30,28,29,44,49,75,6,197,46,83,24,198,7,38,33,206,78]),([w69,w5,w0,w2,w3,w1,w4,w6,w11],[11,12,7,5,2,14,16,25,6,13,26,76,3,4,114,22,20,33,19,15,74,115,82,113,164,0])]
noncomputable def stop_G8x1:=[([w5,w0,w2,w3,w55,w1,w4,w6,w8],[1,5,17,7,10,15,9,11,6,4,32,2,26,3,8,25,23,18,22,27,14,38,73,21,78,91,165,74,0]),([w5,w0,w2,w3,w1,w279,w4,w6],[73,7,3,13,4,1,39,28,44,148,2,6,14,131,30,83,35,149,69,45,49,10,80,85,86,79]),([w5,w0,w2,w3,w1,w4,w97,w6],[88,6,28,4,1,39,7,24,42,9,46,44,109,3,2,73,108,59,35,41,80,85,86,79,0]),([w31,w5,w0,w2,w1,w4,w6,w8],[1,5,12,10,4,24,7,9,15,11,6,77,81,3,90,84,14,26,13,73,89,0]),([w5,w0,w2,w3,w1,w4,w18,w6],[74,21,2,10,5,7,1,17,15,11,19,121,93,3,75,120,8,12,23,31,33,73,119,0]),([w5,w0,w2,w3,w1,w4,w6,w11,w8],[1,5,17,7,14,9,26,2,11,3,4,73,6,167,22,27,78,34,10,15,16,103,74,95,91,203,0])]
noncomputable def stop_G8x2:=[([w194,w5,w0,w2,w3,w1,w4,w6],[73,2,3,41,4,1,14,35,176,6,24,21,177,174,29,98,12,36,175,80,75,76]),([w195,w5,w0,w2,w3,w1,w4,w6],[73,2,3,4,45,1,35,39,185,6,24,30,44,172,10,12,92,14,9,21,225,75,80,79]),([w5,w0,w2,w3,w22,w1,w4,w6,w8],[1,5,17,7,10,9,15,11,3,4,2,6,73,8,25,23,18,22,27,14,26,34,21,103,78,94,95,91,77,96,92,74,0]),([w144,w5,w0,w2,w3,w4,w6,w11],[74,2,6,9,4,7,11,13,14,16,12,83,112,75,1,5,10,8,217,20,73,216,0]),([w60,w5,w0,w2,w3,w4,w6,w11],[73,3,4,2,9,1,24,170,7,6,10,14,26,161,168,75,12,22,16,169,0]),([w5,w0,w2,w64,w1,w4,w6],[74,21,24,111,11,5,17,2,9,13,16,31,1,4,75,8,12,20,73,105,0]),([w5,w0,w2,w3,w1,w18,w6],[74,21,10,2,5,1,121,17,13,38,7,19,12,3,8,23,11,75,120,31,82,73,119,93,0]),([w60,w5,w0,w2,w3,w1,w4,w97,w6],[3,4,2,73,9,12,109,26,7,10,108,15,22,6,27,48,16,74,82,75,118,0])]
noncomputable def stop_G8x3:=[([w31,w5,w0,w2,w1,w4,w6],[77,11,6,84,19,81,7,15,90,14,13,3,12,4,10,5,26,1,9,30,76,89,0])]
noncomputable def stop_G8x4:=[([w5,w0,w2,w3,w1,w9,w6,w8],[73,3,4,2,28,1,30,19,9,39,94,46,35,193,6,24,38,75,78,99,41,51,0]),([w101,w5,w0,w2,w3,w1,w4,w6,w8],[3,4,7,1,12,9,26,5,10,73,15,11,2,14,8,25,23,18,22,6,27,88,94,99,74,0]),([w100,w5,w0,w3,w1,w4,w6,w11],[74,43,5,13,17,9,1,16,14,2,7,209,83,4,3,12,75,20,8,37,205,29,10,78,0]),([w5,w0,w2,w3,w1,w4,w295,w6],[74,73,3,2,4,9,16,1,92,28,13,219,8,23,10,20,14,75,100]),([w5,w0,w2,w3,w22,w4,w6,w11],[74,73,2,5,37,13,17,7,1,34,28,33,10,207,49,75,8,11,23,70,20,19,208,76,0]),([w5,w0,w23,w3,w1,w4,w6,w11],[74,73,3,4,2,13,7,16,1,28,9,75,136,8,37,54,58,40,26,132,79,107,0]),([w5,w0,w2,w3,w1,w4,w294,w6],[74,73,3,2,4,21,30,1,15,157,14,19,12,98,8,75,100]),([w121,w5,w0,w2,w3,w1,w6,w8],[73,3,4,2,13,1,14,12,10,77,137,35,9,39,5,6,45,78,41,138,24,15,0]),([w68,w60,w5,w0,w2,w3,w4,w6],[74,73,3,2,4,9,1,154,14,12,48,7,23,10,8,11,75,20,47,76,153,0])]
noncomputable def stop_G8x5:=[([w5,w0,w2,w3,w1,w4,w40,w6],[73,3,2,13,1,12,10,35,21,191,6,24,36,93,184,17,75,189,45,33,51,190,80,76,0]),([w5,w0,w2,w3,w1,w4,w6,w33],[73,3,41,2,4,1,35,183,30,14,39,6,28,44,106,24,182,75,49,83,10,13,21,80,79,0]),([w155,w5,w2,w3,w1,w4,w6,w11],[75,73,2,3,4,9,13,1,16,7,28,144,8,6,14,37,11,20,24,26,123,80,85,143,0]),([w60,w5,w0,w2,w3,w1,w4,w6,w8],[3,4,2,1,12,9,73,10,11,26,7,159,14,15,23,22,6,27,47,16,74,99,93,75,118,0]),([w120,w5,w0,w2,w3,w1,w4,w6,w8],[11,6,4,7,12,14,25,5,15,9,2,19,3,128,10,73,8,18,22,27,32,83,74,0])]
noncomputable def stop_D8:=(BN (BN (BL stop_G8x0) (BL stop_G8x1)) (BN (BL stop_G8x2) (BN (BL stop_G8x3) (BN (BL stop_G8x4) (BL stop_G8x5)))))
set_option maxHeartbeats 0 in theorem stop_C8x0 : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x1 : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x2 : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x3 : K true stop_T stop_t 7 stop_D7 stop_G8x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x4 : K true stop_T stop_t 7 stop_D7 stop_G8x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x5 : K true stop_T stop_t 7 stop_D7 stop_G8x5 = true := rfl
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LN (LL stop_B stop_W stop_I7 stop_C8x0) (LL stop_B stop_W stop_I7 stop_C8x1)) (LN (LL stop_B stop_W stop_I7 stop_C8x2) (LN (LL stop_B stop_W stop_I7 stop_C8x3) (LN (LL stop_B stop_W stop_I7 stop_C8x4) (LL stop_B stop_W stop_I7 stop_C8x5)))))
noncomputable def stop_G9x0:=[([w121,w5,w0,w2,w3,w1,w4,w6],[77,139,6,145,14,141,7,10,15,3,2,73,4,13,26,140,9,22,12,31,29,74,0]),([w5,w0,w2,w3,w1,w4,w6,w8],[77,95,150,19,17,4,7,65,11,5,10,2,15,25,78,91,14,59,32,26,162,6,22,9,13,74,0]),([w5,w0,w2,w3,w1,w4,w9,w6],[74,1,5,12,21,32,19,4,30,195,3,82,2,16,188,73,6,24,194,75,78,22,29,38,0]),([w5,w0,w2,w3,w1,w4,w6,w11],[74,1,5,12,2,14,13,130,4,16,102,146,29,142,32,3,9,73,6,7,26,147,83,22,33,10,85,86,104,0]),([w144,w5,w0,w2,w3,w1,w4,w6],[74,5,16,17,1,32,82,24,117,4,6,13,2,19,9,29,8,12,75,20,218,101,0]),([w60,w5,w0,w2,w3,w1,w4,w6],[75,3,4,2,9,12,6,104,152,24,13,16,10,73,158,7,151,74,26,92,14,22,31,48,102,0]),([w5,w0,w2,w3,w22,w1,w4,w6],[74,1,5,17,21,96,10,13,2,7,19,9,12,3,15,215,199,8,75,31,14,16,33,93,101,85,80,86,82,104,73,0]),([w100,w5,w0,w3,w1,w4,w6],[11,6,74,40,21,2,4,3,201,12,14,82,43,213,29,200,86,16,9,22,202,79,0]),([w68,w5,w0,w2,w3,w1,w4,w6],[74,32,5,17,29,1,21,163,14,2,3,4,9,12,15,10,16,8,37,11,75,20,48,98,102,156,155,73,0])]
noncomputable def stop_D9:=(BL stop_G9x0)
set_option maxHeartbeats 0 in theorem stop_C9x0 : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LL stop_B stop_W stop_I8 stop_C9x0)
noncomputable def stop_G10x0:=[([w5,w0,w2,w3,w1,w4,w6],[1,5,12,7,10,13,21,101,79,124,80,4,14,3,2,29,9,6,32,19,16,15,82,100,22,0])]
noncomputable def stop_D10:=(BL stop_G10x0)
set_option maxHeartbeats 0 in theorem stop_C10x0 : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := rfl
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_C10x0)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearchT stop_B stop_I10 53 (rfl)
def m1_T : Nat := 0xeae8eae8eae8eae8eae8eae8eae8eae8
def m1_R : List Nat := [0,1,2,3]
def m1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem m1_B : baseOK m1_T m1_R m1_E = true := rfl
def m1_Z : List SliceD := []
theorem m1_Y : ∀ s ∈ m1_Z, SliceN false m1_R m1_T s := by
  intro s hs; cases hs
def m1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def m1_t : Tabs := (0,7,m1_C.map (mkCut false m1_Z),(RN (RN (RN (RL (5,4)) (RL (9,1))) (RN (RL (5,1)) (RL (6,10)))) (RN (RN (RL (3,1)) (RL (6,12))) (RL (3,10)))),(RN (RL (3,4,2,5,1,6)) (RL (5,2,4,3,1,6))))
theorem m1_W : TabsP false m1_R m1_T m1_t := ⟨cutsGoodT m1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m1_D3 : BTree StP := BL []
theorem m1_I3 : LevelNT false m1_T 3 m1_D3 := levelEmpty
noncomputable def m1_G4x0:=[([w5,w0,w2,w3],[4,6,3,7,5,1,2,8,9])]
noncomputable def m1_D4:=(BL m1_G4x0)
set_option maxHeartbeats 0 in theorem m1_C4x0 : K false m1_T m1_t 3 m1_D3 m1_G4x0 = true := rfl
theorem m1_I4 : LevelNT false m1_T 4 m1_D4 := (LL m1_B m1_W m1_I3 m1_C4x0)
theorem m1_L : LowN false m1_R m1_T 5 := lowSearchT m1_B m1_I4 5 (rfl)
def m2_T : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def m2_R : List Nat := [0,1,2]
def m2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem m2_B : baseOK m2_T m2_R m2_E = true := rfl
def m2_Z : List SliceD := []
theorem m2_Y : ∀ s ∈ m2_Z, SliceN false m2_R m2_T s := by
  intro s hs; cases hs
def m2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def m2_t : Tabs := (0,6,m2_C.map (mkCut false m2_Z),(RN (RN (RN (RL (5,4)) (RL (6,2))) (RL (3,1))) (RN (RN (RL (6,4)) (RL (5,1))) (RL (3,2)))),RE)
theorem m2_W : TabsP false m2_R m2_T m2_t := ⟨cutsGoodT m2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m2_D2 : BTree StP := BL []
theorem m2_I2 : LevelNT false m2_T 2 m2_D2 := levelEmpty
noncomputable def m2_G3x0:=[([w5,w0,w2],[1,3,5,2,4,6])]
noncomputable def m2_D3:=(BL m2_G3x0)
set_option maxHeartbeats 0 in theorem m2_C3x0 : K false m2_T m2_t 2 m2_D2 m2_G3x0 = true := rfl
theorem m2_I3 : LevelNT false m2_T 3 m2_D3 := (LL m2_B m2_W m2_I2 m2_C3x0)
theorem m2_L : LowN false m2_R m2_T 4 := lowSearchT m2_B m2_I3 63 (rfl)
def m3_T : Nat := 0xfeeefaa8feeefaa8feeefaa8feeefaa8
def m3_R : List Nat := [0,1,2,3,4]
def m3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem m3_B : baseOK m3_T m3_R m3_E = true := rfl
def m3_Z : List SliceD := [(0x33333333333333333333333333333333,5,[0,2,3,4]),(0xffff0000ffff0000ffff0000ffff,5,[0,2,3,1]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0,1,4,3]),(0xff00ff00ff00ff00ff00ff00ff00ff,5,[0,1,4,2]),(0x3333000033330000333300003333,4,[0,2,3]),(0xf000f000f000f000f000f000f000f,4,[0,1,4])]
theorem m3_Y : ∀ s ∈ m3_Z, SliceN false m3_R m3_T s := by
  unfold m3_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) m3_B m1_B m1_L rfl,mkSlice (w:=0) m3_B m1_B m1_L rfl,mkSlice (w:=0) m3_B m1_B m1_L rfl,mkSlice (w:=0) m3_B m1_B m1_L rfl,mkSlice (w:=0) m3_B m2_B m2_L rfl,mkSlice (w:=0) m3_B m2_B m2_L rfl,by simp⟩
def m3_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (0,[])) (RL (2,[]))) (RL (5,[]))) (RN (RN (RL (4,[])) (RL (3,[]))) (RL (1,[]))))
def m3_t : Tabs := (6,20,m3_C.map (mkCut false m3_Z),(RN (RN (RN (RN (RN (RL (3,1)) (RL (9,8))) (RL (5,4))) (RN (RL (17,1)) (RL (18,6)))) (RN (RN (RN (RL (12,24)) (RL (3,2))) (RL (18,20))) (RN (RL (5,1)) (RL (18,10))))) (RN (RN (RN (RN (RL (12,20)) (RL (18,2))) (RL (3,10))) (RN (RL (9,1)) (RL (18,24)))) (RN (RN (RN (RL (12,6)) (RL (5,20))) (RL (9,24))) (RN (RL (12,10)) (RL (3,6)))))),(RN (RN (RN (RN (RL (5,10,1,12,6,3)) (RL (9,20,8,17,1,12))) (RL (17,10,24,3,1,18))) (RN (RL (3,20,1,18,6,5)) (RL (5,24,20,9,1,12)))) (RN (RN (RN (RL (9,6,10,3,1,12)) (RL (5,24,4,17,1,12))) (RL (3,24,10,9,1,18))) (RN (RL (17,6,20,3,1,18)) (RL (9,20,24,5,1,12))))))
theorem m3_W : TabsP false m3_R m3_T m3_t := ⟨cutsGoodT m3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m3_D5 : BTree StP := BL []
theorem m3_I5 : LevelNT false m3_T 5 m3_D5 := levelEmpty
noncomputable def m3_G6x0:=[([w5,w0,w2,w17,w3,w1],[4,13,17,5,19,6,28,30,9,2,21,35]),([w5,w0,w2,w21,w3,w1],[11,13,4,16,29,5,6,1,9,2,30,26]),([w5,w0,w2,w3,w51,w1],[14,15,8,10,32,5,7,1,17,3,31,25]),([w5,w0,w2,w3,w1,w85],[12,4,11,1,6,22,9,29,2,28,34]),([w5,w0,w2,w3,w1,w10],[10,14,8,7,22,23,1,12,3,32,33,27]),([w5,w0,w7,w2,w3,w1],[8,4,18,16,27,6,5,7,21,3,2,28,24]),([w5,w0,w2,w3,w1,w84],[3,2,11,12,33,7,1,20,6,4,34,21]),([w5,w0,w2,w3,w14,w1],[10,8,15,9,5,7,27,31,3,21,36])]
noncomputable def m3_D6:=(BL m3_G6x0)
set_option maxHeartbeats 0 in theorem m3_C6x0 : K false m3_T m3_t 5 m3_D5 m3_G6x0 = true := rfl
theorem m3_I6 : LevelNT false m3_T 6 m3_D6 := (LL m3_B m3_W m3_I5 m3_C6x0)
noncomputable def m3_G7x0:=[([w5,w0,w2,w3,w1],[10,11,5,4,7,3,15,22,1,6,23,9,12,8,14,13,2,0])]
noncomputable def m3_D7:=(BL m3_G7x0)
set_option maxHeartbeats 0 in theorem m3_C7x0 : K false m3_T m3_t 6 m3_D6 m3_G7x0 = true := rfl
theorem m3_I7 : LevelNT false m3_T 7 m3_D7 := (LL m3_B m3_W m3_I6 m3_C7x0)
theorem m3_L : LowN false m3_R m3_T 8 := lowSearchT m3_B m3_I7 48 (rfl)
def m4_T : Nat := 0xe8a8e8a8e8a8e8a8e8a8e8a8e8a8e8a8
def m4_R : List Nat := [0,1,2,3]
def m4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem m4_B : baseOK m4_T m4_R m4_E = true := rfl
def m4_Z : List SliceD := []
theorem m4_Y : ∀ s ∈ m4_Z, SliceN false m4_R m4_T s := by
  intro s hs; cases hs
def m4_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def m4_t : Tabs := (0,7,m4_C.map (mkCut false m4_Z),(RN (RN (RN (RL (5,4)) (RL (5,1))) (RN (RL (3,1)) (RL (3,10)))) (RN (RN (RL (14,12)) (RL (14,6))) (RL (14,10)))),(RN (RL (3,12,10,5,1,14)) (RL (5,10,4,3,1,14))))
theorem m4_W : TabsP false m4_R m4_T m4_t := ⟨cutsGoodT m4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m4_D3 : BTree StP := BL []
theorem m4_I3 : LevelNT false m4_T 3 m4_D3 := levelEmpty
noncomputable def m4_G4x0:=[([w5,w0,w2,w3],[7,2,5,3,4,6,1,8,9])]
noncomputable def m4_D4:=(BL m4_G4x0)
set_option maxHeartbeats 0 in theorem m4_C4x0 : K false m4_T m4_t 3 m4_D3 m4_G4x0 = true := rfl
theorem m4_I4 : LevelNT false m4_T 4 m4_D4 := (LL m4_B m4_W m4_I3 m4_C4x0)
theorem m4_L : LowN false m4_R m4_T 5 := lowSearchT m4_B m4_I4 5 (rfl)
def m5_T : Nat := 0xeae8ea88eae8ea88eae8ea88eae8ea88
def m5_R : List Nat := [0,1,2,3,4]
def m5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,1,9),(4,5,21)]
theorem m5_B : baseOK m5_T m5_R m5_E = true := rfl
def m5_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,5,[0,1,3,2]),(0xffff0000ffff0000ffff0000ffff0000,5,[0,1,2,3])]
theorem m5_Y : ∀ s ∈ m5_Z, SliceN false m5_R m5_T s := by
  unfold m5_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) m5_B m4_B m4_L rfl,mkSlice (w:=16) m5_B m1_B m1_L rfl,by simp⟩
def m5_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def m5_t : Tabs := (2,10,m5_C.map (mkCut false m5_Z),(RN (RN (RN (RN (RL (9,8)) (RL (21,5))) (RL (3,6))) (RN (RL (3,1)) (RL (14,6)))) (RN (RN (RN (RL (14,12)) (RL (9,17))) (RL (21,17))) (RN (RL (14,10)) (RL (22,6))))),(RN (RN (RL (14,17,10,21,6,9)) (RL (21,6,20,3,5,22))) (RL (3,12,10,9,1,14))))
theorem m5_W : TabsP false m5_R m5_T m5_t := ⟨cutsGoodT m5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m5_D5 : BTree StP := BL []
theorem m5_I5 : LevelNT false m5_T 5 m5_D5 := levelEmpty
noncomputable def m5_G6x0:=[([w5,w0,w2,w3,w1],[5,10,2,12,4,3,6,7,1,8,15,9,13,14,11])]
noncomputable def m5_D6:=(BL m5_G6x0)
set_option maxHeartbeats 0 in theorem m5_C6x0 : K false m5_T m5_t 5 m5_D5 m5_G6x0 = true := rfl
theorem m5_I6 : LevelNT false m5_T 6 m5_D6 := (LL m5_B m5_W m5_I5 m5_C6x0)
theorem m5_L : LowN false m5_R m5_T 7 := lowSearchT m5_B m5_I6 48 (rfl)
def m6_T : Nat := 0xfeeefae8feeefae8feeefae8feeefae8
def m6_R : List Nat := [0,1,2,3,4]
def m6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem m6_B : baseOK m6_T m6_R m6_E = true := rfl
def m6_Z : List SliceD := [(0x33333333333333333333333333333333,5,[0,2,3,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0,1,4,3])]
theorem m6_Y : ∀ s ∈ m6_Z, SliceN false m6_R m6_T s := by
  unfold m6_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) m6_B m1_B m1_L rfl,mkSlice (w:=0) m6_B m1_B m1_L rfl,by simp⟩
def m6_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def m6_t : Tabs := (2,11,m6_C.map (mkCut false m6_Z),(RN (RN (RN (RN (RL (3,1)) (RL (12,24))) (RL (5,20))) (RN (RN (RL (3,10)) (RL (18,10))) (RL (18,24)))) (RN (RN (RN (RL (5,1)) (RL (12,20))) (RL (17,1))) (RN (RL (9,1)) (RL (6,10))))),(RN (RN (RL (5,8,4,9,1,12)) (RL (18,1,16,3,2,17))) (RL (12,1,8,5,4,9))))
theorem m6_W : TabsP false m6_R m6_T m6_t := ⟨cutsGoodT m6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m6_D5 : BTree StP := BL []
theorem m6_I5 : LevelNT false m6_T 5 m6_D5 := levelEmpty
noncomputable def m6_G6x0:=[([w5,w0,w2,w3,w1],[3,7,8,6,10,12,13,2,9,11,1,4,5,14,16,15])]
noncomputable def m6_D6:=(BL m6_G6x0)
set_option maxHeartbeats 0 in theorem m6_C6x0 : K false m6_T m6_t 5 m6_D5 m6_G6x0 = true := rfl
theorem m6_I6 : LevelNT false m6_T 6 m6_D6 := (LL m6_B m6_W m6_I5 m6_C6x0)
theorem m6_L : LowN false m6_R m6_T 7 := lowSearchT m6_B m6_I6 48 (rfl)
def m7_T : Nat := 0xe888e888e888e888e888e888e888e888
def m7_R : List Nat := [0,1,2,3]
def m7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13)]
theorem m7_B : baseOK m7_T m7_R m7_E = true := rfl
def m7_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,1,3])]
theorem m7_Y : ∀ s ∈ m7_Z, SliceN false m7_R m7_T s := by
  unfold m7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) m7_B m2_B m2_L rfl,by simp⟩
def m7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m7_t : Tabs := (1,0,m7_C.map (mkCut false m7_Z),RE,RE)
theorem m7_W : TabsP false m7_R m7_T m7_t := ⟨cutsGoodT m7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m7_D3 : BTree StP := BL []
theorem m7_I3 : LevelNT false m7_T 3 m7_D3 := levelEmpty
noncomputable def m7_G4x0:=[([w5,w0,w2,w3],[1])]
noncomputable def m7_D4:=(BL m7_G4x0)
set_option maxHeartbeats 0 in theorem m7_C4x0 : K false m7_T m7_t 3 m7_D3 m7_G4x0 = true := rfl
theorem m7_I4 : LevelNT false m7_T 4 m7_D4 := (LL m7_B m7_W m7_I3 m7_C4x0)
theorem m7_L : LowN false m7_R m7_T 5 := lowSearchT m7_B m7_I4 5 (rfl)
def m8_T : Nat := 0xeee8eee8eee8eee8eee8eee8eee8eee8
def m8_R : List Nat := [0,1,2,3]
def m8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem m8_B : baseOK m8_T m8_R m8_E = true := rfl
def m8_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,3])]
theorem m8_Y : ∀ s ∈ m8_Z, SliceN false m8_R m8_T s := by
  unfold m8_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) m8_B m2_B m2_L rfl,by simp⟩
def m8_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m8_t : Tabs := (1,0,m8_C.map (mkCut false m8_Z),RE,RE)
theorem m8_W : TabsP false m8_R m8_T m8_t := ⟨cutsGoodT m8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m8_D3 : BTree StP := BL []
theorem m8_I3 : LevelNT false m8_T 3 m8_D3 := levelEmpty
noncomputable def m8_G4x0:=[([w5,w0,w2,w3],[1])]
noncomputable def m8_D4:=(BL m8_G4x0)
set_option maxHeartbeats 0 in theorem m8_C4x0 : K false m8_T m8_t 3 m8_D3 m8_G4x0 = true := rfl
theorem m8_I4 : LevelNT false m8_T 4 m8_D4 := (LL m8_B m8_W m8_I3 m8_C4x0)
theorem m8_L : LowN false m8_R m8_T 5 := lowSearchT m8_B m8_I4 5 (rfl)
def m9_T : Nat := 0xeee8eae8eee8eae8eee8eae8eee8eae8
def m9_R : List Nat := [0,1,2,3,4]
def m9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,10,26)]
theorem m9_B : baseOK m9_T m9_R m9_E = true := rfl
def m9_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,5,[0,1,2,3]),(0xffff0000ffff0000ffff0000ffff,5,[0,1,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0,1,3,4])]
theorem m9_Y : ∀ s ∈ m9_Z, SliceN false m9_R m9_T s := by
  unfold m9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) m9_B m8_B m8_L rfl,mkSlice (w:=0) m9_B m1_B m1_L rfl,mkSlice (w:=0) m9_B m4_B m4_L rfl,by simp⟩
def m9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def m9_t : Tabs := (3,9,m9_C.map (mkCut false m9_Z),(RN (RN (RN (RN (RL (5,4)) (RL (6,10))) (RL (3,10))) (RN (RL (5,1)) (RL (26,10)))) (RN (RN (RL (3,1)) (RL (9,1))) (RN (RL (26,18)) (RL (6,12))))),(RN (RN (RL (5,10,4,9,1,6)) (RL (3,12,10,5,1,6))) (RL (9,18,10,3,1,26))))
theorem m9_W : TabsP false m9_R m9_T m9_t := ⟨cutsGoodT m9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m9_D5 : BTree StP := BL []
theorem m9_I5 : LevelNT false m9_T 5 m9_D5 := levelEmpty
noncomputable def m9_G6x0:=[([w5,w0,w2,w3,w1],[5,8,3,10,6,9,12,4,1,2,7,13,11,15,14])]
noncomputable def m9_D6:=(BL m9_G6x0)
set_option maxHeartbeats 0 in theorem m9_C6x0 : K false m9_T m9_t 5 m9_D5 m9_G6x0 = true := rfl
theorem m9_I6 : LevelNT false m9_T 6 m9_D6 := (LL m9_B m9_W m9_I5 m9_C6x0)
theorem m9_L : LowN false m9_R m9_T 7 := lowSearchT m9_B m9_I6 48 (rfl)
def m10_T : Nat := 0xeaaae888eaaae888eaaae888eaaae888
def m10_R : List Nat := [0,1,2,3,4]
def m10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,1,17)]
theorem m10_B : baseOK m10_T m10_R m10_E = true := rfl
def m10_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,5,[0,1,3,4])]
theorem m10_Y : ∀ s ∈ m10_Z, SliceN false m10_R m10_T s := by
  unfold m10_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) m10_B m1_B m1_L rfl,by simp⟩
def m10_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m10_t : Tabs := (1,0,m10_C.map (mkCut false m10_Z),RE,RE)
theorem m10_W : TabsP false m10_R m10_T m10_t := ⟨cutsGoodT m10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m10_D4 : BTree StP := BL []
theorem m10_I4 : LevelNT false m10_T 4 m10_D4 := levelEmpty
noncomputable def m10_G5x0:=[([w5,w0,w2,w3,w1],[1])]
noncomputable def m10_D5:=(BL m10_G5x0)
set_option maxHeartbeats 0 in theorem m10_C5x0 : K false m10_T m10_t 4 m10_D4 m10_G5x0 = true := rfl
theorem m10_I5 : LevelNT false m10_T 5 m10_D5 := (LL m10_B m10_W m10_I4 m10_C5x0)
theorem m10_L : LowN false m10_R m10_T 6 := lowSearchT m10_B m10_I5 48 (rfl)
def m11_T : Nat := 0xeae8e8e8eae8e8e8eae8e8e8eae8e8e8
def m11_R : List Nat := [0,1,2,3,4]
def m11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,17,25),(4,9,25)]
theorem m11_B : baseOK m11_T m11_R m11_E = true := rfl
def m11_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,5,[0,1,2,3])]
theorem m11_Y : ∀ s ∈ m11_Z, SliceN false m11_R m11_T s := by
  unfold m11_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) m11_B m1_B m1_L rfl,by simp⟩
def m11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m11_t : Tabs := (1,0,m11_C.map (mkCut false m11_Z),RE,RE)
theorem m11_W : TabsP false m11_R m11_T m11_t := ⟨cutsGoodT m11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m11_D4 : BTree StP := BL []
theorem m11_I4 : LevelNT false m11_T 4 m11_D4 := levelEmpty
noncomputable def m11_G5x0:=[([w5,w0,w2,w3,w1],[1])]
noncomputable def m11_D5:=(BL m11_G5x0)
set_option maxHeartbeats 0 in theorem m11_C5x0 : K false m11_T m11_t 4 m11_D4 m11_G5x0 = true := rfl
theorem m11_I5 : LevelNT false m11_T 5 m11_D5 := (LL m11_B m11_W m11_I4 m11_C5x0)
theorem m11_L : LowN false m11_R m11_T 6 := lowSearchT m11_B m11_I5 48 (rfl)
def m12_T : Nat := 0xfeeeeeeefaa8e8a8feeeeeeefaa8e8a8
def m12_R : List Nat := [0,1,2,3,4,5]
def m12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14),(4,9,25),(5,1,33)]
theorem m12_B : baseOK m12_T m12_R m12_E = true := rfl
def m12_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,8,[0,1,2,3,5]),(0xffffffff00000000ffffffff,7,[0,2,3,1,4]),(0xff00ff00ff00ff00ff00ff00ff00ff00,7,[0,1,2,4,5]),(0x333333330000000033333333,5,[0,2,3,4]),(0xffff0000ffff0000ffff0000ffff,7,[0,1,5,2,3]),(0x33333333333333333333333333333333,6,[0,2,3,4,5]),(0x33003300330033003300330033003300,5,[0,2,4,5]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,6,[0,1,5,3,4]),(0xff000000ff000000ff000000ff0000,5,[0,1,5,2]),(0xf0000000f0000000f0000000f0000,4,[0,1,5]),(0xff000000ff000000ff000000ff,5,[0,1,5,2]),(0x330033000000000033003300,4,[0,2,4])]
theorem m12_Y : ∀ s ∈ m12_Z, SliceN false m12_R m12_T s := by
  unfold m12_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) m12_B m3_B m3_L rfl,mkSlice (w:=0) m12_B m5_B m5_L rfl,mkSlice (w:=8) m12_B m6_B m6_L rfl,mkSlice (w:=0) m12_B m7_B m7_L rfl,mkSlice (w:=0) m12_B m9_B m9_L rfl,mkSlice (w:=0) m12_B m10_B m10_L rfl,mkSlice (w:=8) m12_B m1_B m1_L rfl,mkSlice (w:=0) m12_B m11_B m11_L rfl,mkSlice (w:=16) m12_B m1_B m1_L rfl,mkSlice (w:=16) m12_B m2_B m2_L rfl,mkSlice (w:=0) m12_B m1_B m1_L rfl,mkSlice (w:=8) m12_B m2_B m2_L rfl,by simp⟩
def m12_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (9,[])) (RL (0,[(1,1,3)]))) (RL (10,[]))) (RN (RN (RL (8,[])) (RL (0,[(1,0,2)]))) (RL (2,[(1,2,4)])))) (RN (RN (RN (RL (7,[])) (RL (0,[(1,1,2)]))) (RL (5,[]))) (RN (RN (RL (11,[])) (RL (1,[(0,2,4),(1,3,5)]))) (RL (0,[(0,0,2),(1,5,1)]))))) (RN (RN (RN (RN (RL (6,[])) (RL (3,[(0,2,3)]))) (RL (1,[]))) (RN (RN (RL (2,[])) (RL (1,[(0,2,4)]))) (RL (4,[(1,2,3)])))) (RN (RN (RN (RL (3,[])) (RL (0,[(1,0,4)]))) (RL (4,[]))) (RN (RN (RL (0,[])) (RL (0,[(1,0,1)]))) (RL (0,[(1,2,4)]))))))
def m12_t : Tabs := (24,38,m12_C.map (mkCut false m12_Z),(RN (RN (RN (RN (RN (RN (RL (34,6)) (RL (34,52))) (RL (14,10))) (RN (RL (28,44)) (RL (28,26)))) (RN (RN (RN (RL (25,17)) (RL (5,17))) (RL (25,56))) (RN (RL (25,26)) (RL (5,12))))) (RN (RN (RN (RN (RL (14,12)) (RL (5,4))) (RL (34,56))) (RN (RL (28,52)) (RL (5,9)))) (RN (RN (RL (3,6)) (RL (3,17))) (RN (RL (28,12)) (RL (34,1)))))) (RN (RN (RN (RN (RN (RL (14,6)) (RL (34,10))) (RL (34,32))) (RN (RL (25,9)) (RL (34,36)))) (RN (RN (RN (RL (33,1)) (RL (34,18))) (RL (33,9))) (RN (RL (5,36)) (RL (14,9))))) (RN (RN (RN (RN (RL (5,1)) (RL (3,22))) (RL (34,48))) (RN (RL (28,56)) (RL (5,6)))) (RN (RN (RL (3,9)) (RL (28,24))) (RN (RL (33,44)) (RL (33,17))))))),(RN (RN (RN (RN (RN (RL (14,52,12,34,6,28)) (RL (14,56,12,34,6,28))) (RN (RL (25,44,56,5,9,28)) (RL (34,9,32,3,10,33)))) (RN (RN (RL (33,6,36,3,1,34)) (RL (5,56,36,25,1,28))) (RL (5,10,6,3,1,14)))) (RN (RN (RN (RL (28,9,56,5,12,25)) (RL (33,6,32,5,1,34))) (RL (28,1,56,3,26,33))) (RN (RN (RL (14,56,12,34,10,28)) (RL (34,9,40,3,2,33))) (RL (14,52,44,34,6,28))))) (RN (RN (RN (RN (RL (5,26,6,25,1,14)) (RL (34,1,32,3,2,33))) (RL (3,12,6,5,1,14))) (RN (RN (RL (25,12,24,5,9,28)) (RL (25,44,10,33,9,28))) (RL (3,52,6,33,17,34)))) (RN (RN (RN (RL (25,6,26,3,17,14)) (RL (3,26,1,14,6,25))) (RL (14,17,10,5,6,25))) (RN (RN (RL (3,36,6,33,1,34)) (RL (34,1,12,3,10,5))) (RL (34,1,56,5,36,25)))))))
theorem m12_W : TabsP false m12_R m12_T m12_t := ⟨cutsGoodT m12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m12_D3 : BTree StP := BL []
theorem m12_I3 : LevelNT false m12_T 3 m12_D3 := levelEmpty
noncomputable def m12_G4x0:=[([w5,w17,w57,w65],[13,3,6,12,4,5,2,14]),([w7,w54,w17,w28,w4],[16,5,7,6,9,3,1,40]),([w7,w2,w54,w57,w4],[16,5,1,28,29,15,6,40])]
noncomputable def m12_D4:=(BL m12_G4x0)
set_option maxHeartbeats 0 in theorem m12_C4x0 : K false m12_T m12_t 3 m12_D3 m12_G4x0 = true := rfl
theorem m12_I4 : LevelNT false m12_T 4 m12_D4 := (LL m12_B m12_W m12_I3 m12_C4x0)
noncomputable def m12_G5x0:=[([w5,w43,w17,w57,w4],[16,9,1,4,19,7,2,6,39,78,0]),([w7,w54,w17,w3,w1,w4],[16,10,7,22,9,3,40,4,30,1,0]),([w5,w7,w43,w2,w57,w4],[1,15,7,19,4,6,2,5,68,65,0]),([w0,w7,w2,w54,w28,w4],[7,9,4,6,1,5,16,29,40,0]),([w5,w0,w2,w57,w65],[7,6,2,12,14,5,15,65,39,0]),([w5,w0,w17,w28,w65],[13,6,15,2,4,3,12,5,14,39,73,68,0]),([w5,w7,w43,w17,w28,w4],[9,13,6,5,3,25,1,70,73,0]),([w5,w0,w54,w17,w28,w4],[9,16,1,4,3,5,6,40,39,78,0]),([w5,w0,w2,w54,w57,w4],[1,16,5,2,6,15,39,81,78,0])]
noncomputable def m12_D5:=(BL m12_G5x0)
set_option maxHeartbeats 0 in theorem m12_C5x0 : K false m12_T m12_t 4 m12_D4 m12_G5x0 = true := rfl
theorem m12_I5 : LevelNT false m12_T 5 m12_D5 := (LL m12_B m12_W m12_I4 m12_C5x0)
noncomputable def m12_G6x0:=[([w5,w0,w17,w3,w1,w65],[13,39,6,10,1,3,12,4,15,68,42,73,0]),([w5,w0,w95,w1,w4,w13],[7,8,12,39,3,15,1,14,4,2,63,41,72]),([w5,w0,w164,w2,w28,w4],[39,13,1,6,4,19,8,5,11,17,65,12]),([w5,w0,w43,w2,w57,w4],[16,1,5,45,15,2,67,6,7,0]),([w5,w0,w2,w54,w28,w4],[39,3,1,4,6,9,19,16,8,5,2,29,65,79,0]),([w5,w0,w54,w3,w1,w4,w13],[8,16,12,1,39,69,5,52,79,86]),([w5,w0,w43,w17,w28,w4],[16,9,1,39,6,13,3,4,5,68,69,0]),([w5,w0,w2,w28,w4,w65],[14,12,5,19,45,11,8,39,4,3,65]),([w5,w0,w2,w3,w1,w299],[13,20,2,63,3,10,14,24,5,71,42,44,46]),([w5,w0,w7,w43,w2,w28,w4],[1,9,13,2,6,5,7,65,70,68,0]),([w5,w7,w2,w3,w57,w4],[1,8,24,28,19,4,2,15,64,6,7,40,61,0])]
noncomputable def m12_G6x1:=[([w0,w7,w2,w54,w3,w1,w4],[7,22,9,27,5,1,29,8,23,49,41,43,0]),([w5,w7,w43,w17,w3,w1,w4],[9,13,6,3,10,7,25,4,1,40,70,73,0]),([w5,w130,w21,w3,w1,w4],[1,20,11,16,10,3,17,36,39,2,6,4,5,15,24,76]),([w5,w0,w54,w17,w3,w1,w4],[16,1,27,3,5,39,22,17,40,0]),([w5,w7,w38,w3,w1,w4],[30,9,31,11,13,3,12,5,10,7,18,2,82,4,1]),([w5,w2,w17,w3,w57,w4],[39,13,3,1,6,19,14,40,10,67,68,0]),([w5,w0,w7,w2,w95,w1,w4],[1,11,4,9,2,10,6,28,7,5,23,63,70,72]),([w5,w7,w2,w3,w1,w182],[30,9,31,11,13,3,12,10,28,2,18,4,63,64]),([w5,w7,w2,w17,w28,w3,w4],[1,8,25,9,13,7,3,10,6,26,53,40,0]),([w5,w0,w95,w17,w1,w4],[16,11,1,39,3,6,7,4,63,2]),([w7,w2,w3,w1,w88,w20],[11,12,9,14,7,64,4,2,20,42,5,63]),([w5,w0,w2,w28,w65],[39,13,3,6,4,2,15,8,65,5,14,19,12,0]),([w5,w0,w21,w3,w1,w141],[30,1,11,39,14,15,24,7,5,4,18,17,2,63]),([w5,w0,w43,w28,w4,w13],[7,19,9,12,8,16,39,45,79,13,3,41]),([w5,w249,w2,w3,w1,w4],[13,11,9,12,3,63,2,18,7,21,5,10,66,69,43])]
noncomputable def m12_D6:=(BN (BL m12_G6x0) (BL m12_G6x1))
set_option maxHeartbeats 0 in theorem m12_C6x0 : K false m12_T m12_t 5 m12_D5 m12_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem m12_C6x1 : K false m12_T m12_t 5 m12_D5 m12_G6x1 = true := rfl
theorem m12_I6 : LevelNT false m12_T 6 m12_D6 := (LN (LL m12_B m12_W m12_I5 m12_C6x0) (LL m12_B m12_W m12_I5 m12_C6x1))
noncomputable def m12_G7x0:=[([w160,w5,w0,w2,w3,w1,w4],[63,3,1,16,11,24,10,2,13,20,5,6,69,9,41,49,43,44,84,0]),([w5,w0,w21,w3,w1,w4,w13],[63,8,2,9,4,1,16,20,7,11,10,76,42,52,72,0]),([w5,w161,w0,w2,w28,w4],[39,56,13,4,6,1,17,11,8,5,34,19,46,0]),([w5,w0,w2,w21,w28,w3,w4],[39,1,3,10,16,19,2,7,9,22,67,8,4,70,80]),([w5,w7,w2,w3,w1,w4,w20],[12,11,9,13,64,4,7,5,18,10,2,42,1,74,63,0]),([w5,w0,w2,w3,w1,w88,w13],[63,8,21,2,15,3,5,1,10,71,14,20,41]),([w5,w0,w43,w3,w1,w4,w13],[45,7,39,3,10,16,15,8,18,12,71,51,69,0]),([w5,w0,w7,w2,w28,w3,w4],[1,40,9,4,7,10,24,64,2,6,17,8,43,60,70,0]),([w5,w0,w2,w28,w3,w4,w88],[19,12,9,71,21,4,2,3,8,10,14,22,83,44]),([w5,w0,w2,w3,w1,w65],[43,7,3,1,8,41,5,14,6,51,65,4,47,0]),([w5,w0,w2,w3,w1,w141],[39,15,13,3,1,14,17,5,2,11,8,66,18,12,63,48,49,0]),([w5,w0,w43,w2,w28,w4],[39,13,3,16,1,9,5,6,19,45,8,4,2,71,0]),([w5,w7,w2,w17,w3,w1,w4],[63,11,13,3,6,10,9,5,25,1,2,7,26,8,66,53,40,0]),([w5,w0,w2,w28,w3,w4,w13],[45,7,19,39,9,10,8,14,3,70,51,71,69,0]),([w5,w0,w2,w3,w57,w4],[45,7,1,4,15,6,17,2,10,67,35,19,55,40,81,64,0]),([w5,w0,w2,w38,w3,w1,w4],[1,40,7,63,3,5,10,9,2,13,14,20]),([w5,w130,w2,w3,w1,w4],[39,15,13,3,1,6,17,5,2,11,8,66,7,21,18,12,63,0]),([w5,w0,w130,w2,w3,w1,w4],[39,13,15,6,17,1,2,66,5,7,11,63,67])]
noncomputable def m12_G7x1:=[([w5,w0,w2,w3,w1,w4,w303],[12,11,9,13,8,1,4,14,64,5,26,2,10,6,20,41]),([w5,w0,w2,w54,w3,w1,w4],[85,1,16,8,18,27,22,43,5,3,29,65,41,47,64,87,0]),([w5,w0,w2,w263,w3,w1,w4],[40,7,1,43,14,64,3,4,6,2,47,41]),([w5,w0,w129,w2,w3,w1,w4],[39,15,42,8,4,6,2,40,25,18,12]),([w5,w0,w43,w17,w3,w1,w4],[16,39,10,1,6,3,7,40,4,15,26,69,68,0]),([w5,w0,w2,w3,w1,w4,w310],[13,11,9,63,3,20,2,12,14,5,10,68]),([w5,w0,w2,w107,w3,w1,w4],[1,11,9,13,8,4,64,14,3,5,17,2,10,6,23,43,50,42]),([w5,w0,w2,w3,w1,w4,w309],[8,11,21,9,4,1,63,2,65,3,20,49,43,50]),([w159,w5,w0,w21,w3,w1,w4],[39,3,5,6,7,63,24,27,2,37,18,17,11,67,0]),([w5,w0,w2,w3,w1,w4,w65],[45,7,43,3,14,4,12,47,8,18,11,65,41,0])]
noncomputable def m12_G7x2:=[([w5,w0,w164,w2,w3,w1,w4],[39,42,8,4,6,12,40,47,17,18,0]),([w5,w0,w38,w3,w1,w4],[40,1,14,12,2,10,20,9,13,63,4,3,32,5,0]),([w5,w0,w2,w95,w1,w4],[39,15,14,3,1,4,2,7,6,11,8,18,77,41,72,0]),([w5,w0,w2,w95,w21,w1,w4],[39,1,3,15,14,63,2,7,4,6,18,11,41,47,67]),([w5,w0,w17,w3,w1,w4,w13],[13,11,9,63,3,42,14,33,5,2,10,12,68]),([w5,w0,w7,w2,w21,w3,w1,w4],[1,11,9,4,2,23,10,28,7,5,6,49,63,70,72,75,0]),([w0,w7,w2,w3,w1,w4,w88],[11,12,9,21,8,64,4,7,42,17,2,23,5,66,0]),([w5,w0,w247,w7,w2,w3,w1],[64,7,4,2,15,5,32,10,1,24,23,13,17,11,66,40]),([w5,w0,w2,w3,w1,w182],[40,1,14,12,2,10,20,9,13,63,4,3,6,5,46,0]),([w35,w5,w7,w2,w3,w1,w4],[63,2,10,12,31,4,18,40,9,8,23,11,42,0]),([w5,w0,w7,w43,w2,w3,w1,w4],[1,9,13,8,4,40,7,6,23,43,64,41,68,65,0]),([w5,w0,w2,w260,w21,w3,w4],[1,8,16,11,76,3,7,5,6,2,9,41,23,18,67,47]),([w5,w0,w2,w17,w28,w3,w4],[39,13,1,6,9,40,10,14,3,26,68,67,69,0]),([w5,w0,w2,w3,w1,w4,w141],[39,14,15,3,13,12,18,11,66,63,2,41]),([w5,w0,w21,w17,w3,w1,w4],[63,16,1,3,11,4,9,2,33,7,67,10,6,17,49,0]),([w5,w0,w2,w3,w1,w4,w300],[39,8,21,15,12,7,4,22,18,75,3,2,48,63]),([w5,w0,w2,w3,w1,w88,w20],[9,19,17,65,21,2,4,5,1,14,74,26,42,63,0]),([w5,w0,w244,w2,w3,w1,w4],[39,14,40,1,17,8,6,4,64,2,47,43]),([w238,w5,w0,w2,w3,w1,w4],[63,3,12,5,7,10,20,2,21,66,69,11,9,48,41,43,44,0])]
noncomputable def m12_D7:=(BN (BL m12_G7x0) (BN (BL m12_G7x1) (BL m12_G7x2)))
set_option maxHeartbeats 0 in theorem m12_C7x0 : K false m12_T m12_t 6 m12_D6 m12_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem m12_C7x1 : K false m12_T m12_t 6 m12_D6 m12_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem m12_C7x2 : K false m12_T m12_t 6 m12_D6 m12_G7x2 = true := rfl
theorem m12_I7 : LevelNT false m12_T 7 m12_D7 := (LN (LL m12_B m12_W m12_I6 m12_C7x0) (LN (LL m12_B m12_W m12_I6 m12_C7x1) (LL m12_B m12_W m12_I6 m12_C7x2)))
noncomputable def m12_G8x0:=[([w5,w161,w0,w2,w3,w1,w4],[39,42,8,4,17,34,13,14,12,6,44,47,46,0]),([w5,w0,w2,w3,w1,w4,w20],[45,7,2,17,9,5,10,19,12,77,4,13,14,26,1,11,38,48,46,0]),([w5,w0,w2,w28,w3,w4],[19,7,1,17,9,44,50,6,4,45,3,10,2,8,14,12,39,0]),([w5,w127,w0,w2,w3,w1,w4],[39,42,7,2,4,15,6,1,8,40,25,46,0]),([w159,w5,w0,w2,w3,w1,w4],[39,15,13,3,1,2,6,5,17,11,8,66,7,21,18,12,63,44,46,0]),([w5,w0,w2,w21,w3,w1,w4],[1,8,16,59,11,27,18,67,15,22,3,7,2,5,77,10,72,39,49,44,50,48,80,0]),([w5,w0,w2,w3,w1,w4,w88],[12,11,3,58,14,8,15,71,4,22,21,2,5,20,10,17,63,42,48,41,43,44,74,0]),([w35,w5,w0,w2,w3,w1,w4],[42,40,14,13,4,2,12,20,9,10,3,32,63,5,1,46,44,0]),([w5,w0,w7,w2,w3,w1,w4],[1,11,4,62,13,15,8,12,2,40,66,7,5,6,17,10,48,75,41,43,74,0]),([w5,w0,w43,w2,w3,w1,w4],[43,16,1,3,41,7,44,45,6,8,4,18,47,46,71,0]),([w5,w0,w2,w3,w1,w4,w13],[7,20,11,10,54,8,45,5,1,3,63,2,14,12,15,39,48,51,66,0]),([w5,w0,w2,w17,w3,w1,w4],[13,11,1,57,10,14,3,5,25,40,63,6,33,2,15,39,66,48,0]),([w235,w5,w0,w2,w3,w1,w4],[39,14,8,27,22,1,3,12,2,44,40,7,17,18,75,47,50,46,63,0])]
noncomputable def m12_D8:=(BL m12_G8x0)
set_option maxHeartbeats 0 in theorem m12_C8x0 : K false m12_T m12_t 7 m12_D7 m12_G8x0 = true := rfl
theorem m12_I8 : LevelNT false m12_T 8 m12_D8 := (LL m12_B m12_W m12_I7 m12_C8x0)
noncomputable def m12_G9x0:=[([w5,w0,w2,w3,w1,w4],[7,8,1,46,17,5,2,14,4,15,3,44,6,11,48,18,10,12,0])]
noncomputable def m12_D9:=(BL m12_G9x0)
set_option maxHeartbeats 0 in theorem m12_C9x0 : K false m12_T m12_t 8 m12_D8 m12_G9x0 = true := rfl
theorem m12_I9 : LevelNT false m12_T 9 m12_D9 := (LL m12_B m12_W m12_I8 m12_C9x0)
theorem m12_L : LowN false m12_R m12_T 10 := lowSearchT m12_B m12_I9 47 (rfl)
def m13_T : Nat := 0xfeeafce8feeafce8feeafce8feeafce8
def m13_R : List Nat := [0,1,2,3,4]
def m13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,1,17)]
theorem m13_B : baseOK m13_T m13_R m13_E = true := rfl
def m13_Z : List SliceD := [(0x55550000555500005555000055550000,4,[1,2,3])]
theorem m13_Y : ∀ s ∈ m13_Z, SliceN false m13_R m13_T s := by
  unfold m13_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) m13_B m2_B m2_L rfl,by simp⟩
def m13_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m13_t : Tabs := (1,13,m13_C.map (mkCut false m13_Z),(RN (RN (RN (RN (RL (5,4)) (RL (6,18))) (RN (RL (6,4)) (RL (5,9)))) (RN (RN (RL (17,24)) (RL (3,9))) (RL (10,2)))) (RN (RN (RN (RL (3,2)) (RL (10,18))) (RL (6,2))) (RN (RN (RL (12,4)) (RL (17,1))) (RL (6,20))))),(RN (RL (5,18,4,17,1,6)) (RL (3,24,2,17,1,10))))
theorem m13_W : TabsP false m13_R m13_T m13_t := ⟨cutsGoodT m13_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m13_D4 : BTree StP := BL []
theorem m13_I4 : LevelNT false m13_T 4 m13_D4 := levelEmpty
noncomputable def m13_G5x0:=[([w5,w0,w2,w17,w3,w1],[3,10,1,8,9,2,4,16,14,15])]
noncomputable def m13_D5:=(BL m13_G5x0)
set_option maxHeartbeats 0 in theorem m13_C5x0 : K false m13_T m13_t 4 m13_D4 m13_G5x0 = true := rfl
theorem m13_I5 : LevelNT false m13_T 5 m13_D5 := (LL m13_B m13_W m13_I4 m13_C5x0)
noncomputable def m13_G6x0:=[([w5,w0,w2,w3,w1],[14,11,13,12,1,5,7,3,4,2,6,15,16,0])]
noncomputable def m13_D6:=(BL m13_G6x0)
set_option maxHeartbeats 0 in theorem m13_C6x0 : K false m13_T m13_t 5 m13_D5 m13_G6x0 = true := rfl
theorem m13_I6 : LevelNT false m13_T 6 m13_D6 := (LL m13_B m13_W m13_I5 m13_C6x0)
theorem m13_L : LowN false m13_R m13_T 7 := lowSearchT m13_B m13_I6 48 (rfl)
def m14_T : Nat := 0xeac8e8c8eac8e8c8eac8e8c8eac8e8c8
def m14_R : List Nat := [0,1,2,3,4]
def m14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,5,13),(4,9,25)]
theorem m14_B : baseOK m14_T m14_R m14_E = true := rfl
def m14_Z : List SliceD := []
theorem m14_Y : ∀ s ∈ m14_Z, SliceN false m14_R m14_T s := by
  intro s hs; cases hs
def m14_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def m14_t : Tabs := (0,8,m14_C.map (mkCut false m14_Z),(RN (RN (RN (RL (6,4)) (RL (3,9))) (RN (RL (13,9)) (RL (6,18)))) (RN (RN (RL (13,12)) (RL (3,17))) (RN (RL (3,18)) (RL (13,21))))),(RN (RN (RL (6,9,4,3,2,13)) (RL (3,28,2,13,17,6))) (RL (3,12,2,13,9,6))))
theorem m14_W : TabsP false m14_R m14_T m14_t := ⟨cutsGoodT m14_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m14_D4 : BTree StP := BL []
theorem m14_I4 : LevelNT false m14_T 4 m14_D4 := levelEmpty
noncomputable def m14_G5x0:=[([w5,w0,w2,w3,w1],[4,8,7,5,2,3,10,1,6,9,11])]
noncomputable def m14_D5:=(BL m14_G5x0)
set_option maxHeartbeats 0 in theorem m14_C5x0 : K false m14_T m14_t 4 m14_D4 m14_G5x0 = true := rfl
theorem m14_I5 : LevelNT false m14_T 5 m14_D5 := (LL m14_B m14_W m14_I4 m14_C5x0)
theorem m14_L : LowN false m14_R m14_T 6 := lowSearchT m14_B m14_I5 48 (rfl)
def m15_T : Nat := 0xfeeafeeafeeafeeafeeafeeafeeafeea
def m15_R : List Nat := [0,1,2,3]
def m15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem m15_B : baseOK m15_T m15_R m15_E = true := rfl
def m15_Z : List SliceD := []
theorem m15_Y : ∀ s ∈ m15_Z, SliceN false m15_R m15_T s := by
  intro s hs; cases hs
def m15_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def m15_t : Tabs := (0,9,m15_C.map (mkCut false m15_Z),(RN (RN (RN (RN (RL (6,4)) (RL (10,2))) (RL (10,8))) (RN (RL (1,4)) (RL (6,2)))) (RN (RN (RL (1,2)) (RL (12,8))) (RN (RL (1,8)) (RL (12,4))))),(RL (6,8,4,10,2,12)))
theorem m15_W : TabsP false m15_R m15_T m15_t := ⟨cutsGoodT m15_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m15_D3 : BTree StP := BL []
theorem m15_I3 : LevelNT false m15_T 3 m15_D3 := levelEmpty
noncomputable def m15_G4x0:=[([w5,w0,w2,w3],[2,1,6,9,3,4,5,7,8,10])]
noncomputable def m15_D4:=(BL m15_G4x0)
set_option maxHeartbeats 0 in theorem m15_C4x0 : K false m15_T m15_t 3 m15_D3 m15_G4x0 = true := rfl
theorem m15_I4 : LevelNT false m15_T 4 m15_D4 := (LL m15_B m15_W m15_I3 m15_C4x0)
theorem m15_L : LowN false m15_R m15_T 5 := lowSearchT m15_B m15_I4 5 (rfl)
def m16_T : Nat := 0xfeeafcc8feeafcc8feeafcc8feeafcc8
def m16_R : List Nat := [0,1,2,3,4]
def m16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,2,10),(4,1,17)]
theorem m16_B : baseOK m16_T m16_R m16_E = true := rfl
def m16_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,5,[1,2,3,0]),(0xffff0000ffff0000ffff0000ffff0000,5,[0,1,2,3])]
theorem m16_Y : ∀ s ∈ m16_Z, SliceN false m16_R m16_T s := by
  unfold m16_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) m16_B m1_B m1_L rfl,mkSlice (w:=16) m16_B m15_B m15_L rfl,by simp⟩
def m16_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def m16_t : Tabs := (2,10,m16_C.map (mkCut false m16_Z),(RN (RN (RN (RN (RL (3,2)) (RL (3,9))) (RL (10,2))) (RN (RL (12,9)) (RL (17,24)))) (RN (RN (RN (RL (6,2)) (RL (6,20))) (RL (12,5))) (RN (RL (17,20)) (RL (17,1))))),(RN (RN (RN (RL (6,8,4,10,2,12)) (RL (3,24,2,17,9,10))) (RL (10,4,8,6,2,12))) (RN (RL (6,9,5,3,2,12)) (RL (3,20,2,17,5,6)))))
theorem m16_W : TabsP false m16_R m16_T m16_t := ⟨cutsGoodT m16_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m16_D5 : BTree StP := BL []
theorem m16_I5 : LevelNT false m16_T 5 m16_D5 := levelEmpty
noncomputable def m16_G6x0:=[([w5,w0,w2,w3,w1],[3,10,5,7,12,9,6,8,1,2,16,4,13,17,11,14,15])]
noncomputable def m16_D6:=(BL m16_G6x0)
set_option maxHeartbeats 0 in theorem m16_C6x0 : K false m16_T m16_t 5 m16_D5 m16_G6x0 = true := rfl
theorem m16_I6 : LevelNT false m16_T 6 m16_D6 := (LL m16_B m16_W m16_I5 m16_C6x0)
theorem m16_L : LowN false m16_R m16_T 7 := lowSearchT m16_B m16_I6 48 (rfl)
def m17_T : Nat := 0xfeeafcc8fce8fcc8feeafcc8fce8fcc8
def m17_R : List Nat := [0,1,2,3,4,5]
def m17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,2,10),(4,5,21),(5,17,49)]
theorem m17_B : baseOK m17_T m17_R m17_E = true := rfl
def m17_Z : List SliceD := [(0xffffffff00000000ffffffff,7,[1,2,3,0,4]),(0xffff0000ffff0000ffff0000ffff0000,7,[0,1,2,3,5]),(0x55550000000000005555000000000000,4,[1,2,3]),(0xffff000000000000ffff00000000,5,[1,2,3,0]),(0xff00ff00ff00ff00ff00ff00ff00ff,6,[0,1,2,4,5]),(0xffffffff00000000ffffffff00000000,7,[0,1,2,3,4])]
theorem m17_Y : ∀ s ∈ m17_Z, SliceN false m17_R m17_T s := by
  unfold m17_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) m17_B m9_B m9_L rfl,mkSlice (w:=16) m17_B m13_B m13_L rfl,mkSlice (w:=48) m17_B m2_B m2_L rfl,mkSlice (w:=32) m17_B m1_B m1_L rfl,mkSlice (w:=0) m17_B m14_B m14_L rfl,mkSlice (w:=32) m17_B m16_B m16_L rfl,by simp⟩
def m17_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (2,[])) (RL (0,[(1,2,3)]))) (RN (RL (0,[])) (RL (1,[])))) (RN (RN (RL (3,[])) (RL (1,[(1,1,2)]))) (RN (RL (4,[])) (RL (5,[])))))
def m17_t : Tabs := (8,29,m17_C.map (mkCut false m17_Z),(RN (RN (RN (RN (RN (RL (12,5)) (RL (3,9))) (RN (RL (10,2)) (RL (6,20)))) (RN (RN (RL (21,5)) (RL (3,5))) (RN (RL (21,20)) (RL (12,36))))) (RN (RN (RN (RL (3,2)) (RL (3,34))) (RN (RL (6,2)) (RL (3,41)))) (RN (RN (RL (6,4)) (RL (21,52))) (RL (10,8))))) (RN (RN (RN (RN (RL (12,9)) (RL (6,34))) (RN (RL (10,34)) (RL (3,25)))) (RN (RN (RL (3,17)) (RL (49,17))) (RL (49,56)))) (RN (RN (RN (RL (49,41)) (RL (12,40))) (RN (RL (21,17)) (RL (12,24)))) (RN (RN (RL (3,37)) (RL (3,1))) (RL (21,37)))))),(RN (RN (RN (RN (RL (21,41,17,12,5,49)) (RL (3,56,2,49,9,10))) (RL (21,41,5,49,25,12))) (RN (RL (6,17,4,3,2,21)) (RL (3,20,2,21,5,6)))) (RN (RN (RL (10,5,9,3,2,12)) (RL (12,2,8,6,4,10))) (RN (RL (6,9,5,3,2,12)) (RL (3,52,2,21,37,6))))))
theorem m17_W : TabsP false m17_R m17_T m17_t := ⟨cutsGoodT m17_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m17_D4 : BTree StP := BL []
theorem m17_I4 : LevelNT false m17_T 4 m17_D4 := levelEmpty
noncomputable def m17_G5x0:=[([w5,w105,w2,w17,w3,w4],[1,19,7,18,6,10,30,21,16,38])]
noncomputable def m17_D5:=(BL m17_G5x0)
set_option maxHeartbeats 0 in theorem m17_C5x0 : K false m17_T m17_t 4 m17_D4 m17_G5x0 = true := rfl
theorem m17_I5 : LevelNT false m17_T 5 m17_D5 := (LL m17_B m17_W m17_I4 m17_C5x0)
noncomputable def m17_G6x0:=[([w30,w0,w2,w3,w51,w4],[6,11,30,2,38,5,4,7,1,3,17,40]),([w30,w0,w2,w21,w3,w4],[6,9,30,1,12,38,13,4,7,15,3]),([w0,w129,w2,w3,w1,w4],[8,10,2,4,13,39,15,1,12,38,6,3,5,20,30]),([w30,w5,w0,w2,w17,w3,w4],[1,4,19,5,8,18,10,7,30,38,40,0]),([w5,w0,w105,w2,w3,w4],[30,2,1,11,3,9,6,4,5,38,31,43,0]),([w5,w0,w2,w136,w1,w4],[8,14,2,16,9,39,15,3,38,6,12,20,30])]
noncomputable def m17_D6:=(BL m17_G6x0)
set_option maxHeartbeats 0 in theorem m17_C6x0 : K false m17_T m17_t 5 m17_D5 m17_G6x0 = true := rfl
theorem m17_I6 : LevelNT false m17_T 6 m17_D6 := (LL m17_B m17_W m17_I5 m17_C6x0)
noncomputable def m17_G7x0:=[([w5,w0,w2,w3,w61,w1,w4],[8,4,19,42,5,13,28,1,6,44,17,20,29,33,30,32]),([w5,w0,w2,w3,w14,w1,w4],[14,4,2,26,46,3,18,38,12,10,27,5,32,31]),([w5,w127,w0,w2,w3,w1,w4],[39,14,10,8,2,4,15,3,12,38,6,20,5,30,32,0]),([w30,w5,w0,w2,w3,w4],[30,17,22,2,11,5,1,4,3,9,6,7,42,40,0]),([w5,w0,w2,w3,w51,w1,w4],[30,17,2,11,16,38,7,1,14,34,31,41,40,39,0]),([w5,w0,w2,w21,w3,w1,w4],[30,24,1,9,16,38,23,7,12,15,2,31,32,39,0]),([w5,w0,w7,w2,w3,w1,w4],[30,2,1,21,16,9,19,41,11,39,31,32]),([w5,w0,w2,w17,w3,w1,w4],[45,3,1,5,22,8,18,13,10,25,30,35,38,33,31,0])]
noncomputable def m17_D7:=(BL m17_G7x0)
set_option maxHeartbeats 0 in theorem m17_C7x0 : K false m17_T m17_t 6 m17_D6 m17_G7x0 = true := rfl
theorem m17_I7 : LevelNT false m17_T 7 m17_D7 := (LL m17_B m17_W m17_I6 m17_C7x0)
noncomputable def m17_G8x0:=[([w5,w0,w2,w3,w1,w4],[8,14,2,9,36,32,1,4,3,11,37,30,13,17,33,0])]
noncomputable def m17_D8:=(BL m17_G8x0)
set_option maxHeartbeats 0 in theorem m17_C8x0 : K false m17_T m17_t 7 m17_D7 m17_G8x0 = true := rfl
theorem m17_I8 : LevelNT false m17_T 8 m17_D8 := (LL m17_B m17_W m17_I7 m17_C8x0)
theorem m17_L : LowN false m17_R m17_T 9 := lowSearchT m17_B m17_I8 47 (rfl)
def m18_T : Nat := 0xfeeefeeafeeefcc8feeefeeafeeefcc8
def m18_R : List Nat := [0,1,2,3,4,5]
def m18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,2,10),(4,1,17),(5,1,33)]
theorem m18_B : baseOK m18_T m18_R m18_E = true := rfl
def m18_Z : List SliceD := [(0xffffffff00000000ffffffff,8,[1,0,2,3,4])]
theorem m18_Y : ∀ s ∈ m18_Z, SliceN false m18_R m18_T s := by
  unfold m18_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) m18_B m3_B m3_L rfl,by simp⟩
def m18_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m18_t : Tabs := (1,0,m18_C.map (mkCut false m18_Z),RE,RE)
theorem m18_W : TabsP false m18_R m18_T m18_t := ⟨cutsGoodT m18_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m18_D7 : BTree StP := BL []
theorem m18_I7 : LevelNT false m18_T 7 m18_D7 := levelEmpty
noncomputable def m18_G8x0:=[([w5,w0,w2,w3,w1,w4],[1])]
noncomputable def m18_D8:=(BL m18_G8x0)
set_option maxHeartbeats 0 in theorem m18_C8x0 : K false m18_T m18_t 7 m18_D7 m18_G8x0 = true := rfl
theorem m18_I8 : LevelNT false m18_T 8 m18_D8 := (LL m18_B m18_W m18_I7 m18_C8x0)
theorem m18_L : LowN false m18_R m18_T 9 := lowSearchT m18_B m18_I8 47 (rfl)
def m19_T : Nat := 0xeae8eac8eae8eac8eae8eac8eae8eac8
def m19_R : List Nat := [0,1,2,3,4]
def m19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,5,21)]
theorem m19_B : baseOK m19_T m19_R m19_E = true := rfl
def m19_Z : List SliceD := []
theorem m19_Y : ∀ s ∈ m19_Z, SliceN false m19_R m19_T s := by
  intro s hs; cases hs
def m19_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def m19_t : Tabs := (0,8,m19_C.map (mkCut false m19_Z),(RN (RN (RN (RL (9,12)) (RL (6,12))) (RN (RL (3,18)) (RL (6,10)))) (RN (RN (RL (21,17)) (RL (3,17))) (RN (RL (21,5)) (RL (9,17))))),(RN (RN (RL (3,20,2,21,1,6)) (RL (21,2,20,3,17,6))) (RL (3,12,2,9,1,6))))
theorem m19_W : TabsP false m19_R m19_T m19_t := ⟨cutsGoodT m19_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m19_D4 : BTree StP := BL []
theorem m19_I4 : LevelNT false m19_T 4 m19_D4 := levelEmpty
noncomputable def m19_G5x0:=[([w5,w0,w2,w3,w1],[1,6,7,4,8,3,5,2,9,11,10])]
noncomputable def m19_D5:=(BL m19_G5x0)
set_option maxHeartbeats 0 in theorem m19_C5x0 : K false m19_T m19_t 4 m19_D4 m19_G5x0 = true := rfl
theorem m19_I5 : LevelNT false m19_T 5 m19_D5 := (LL m19_B m19_W m19_I4 m19_C5x0)
theorem m19_L : LowN false m19_R m19_T 6 := lowSearchT m19_B m19_I5 48 (rfl)
def m20_T : Nat := 0xfeeefeeafeeefeeafeeefeeafeeefeea
def m20_R : List Nat := [0,1,2,3,4]
def m20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,2,18)]
theorem m20_B : baseOK m20_T m20_R m20_E = true := rfl
def m20_Z : List SliceD := []
theorem m20_Y : ∀ s ∈ m20_Z, SliceN false m20_R m20_T s := by
  intro s hs; cases hs
def m20_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def m20_t : Tabs := (0,11,m20_C.map (mkCut false m20_Z),(RN (RN (RN (RN (RL (1,2)) (RL (18,2))) (RL (10,8))) (RN (RN (RL (1,8)) (RL (12,20))) (RL (10,2)))) (RN (RN (RN (RL (1,4)) (RL (12,24))) (RL (6,2))) (RN (RL (1,16)) (RL (6,20))))),(RN (RL (6,8,4,10,2,12)) (RL (10,4,8,6,2,12))))
theorem m20_W : TabsP false m20_R m20_T m20_t := ⟨cutsGoodT m20_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m20_D4 : BTree StP := BL []
theorem m20_I4 : LevelNT false m20_T 4 m20_D4 := levelEmpty
noncomputable def m20_G5x0:=[([w5,w0,w2,w3,w1],[1,8,10,7,9,11,12,2,6,3,4,5,13])]
noncomputable def m20_D5:=(BL m20_G5x0)
set_option maxHeartbeats 0 in theorem m20_C5x0 : K false m20_T m20_t 4 m20_D4 m20_G5x0 = true := rfl
theorem m20_I5 : LevelNT false m20_T 5 m20_D5 := (LL m20_B m20_W m20_I4 m20_C5x0)
theorem m20_L : LowN false m20_R m20_T 6 := lowSearchT m20_B m20_I5 48 (rfl)
def m21_T : Nat := 0xfeeefae8feecfae8feeefae8feecfae8
def m21_R : List Nat := [0,1,2,3,4,5]
def m21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,2,18),(5,17,49)]
theorem m21_B : baseOK m21_T m21_R m21_E = true := rfl
def m21_Z : List SliceD := [(0xffffffff00000000ffffffff,7,[1,0,2,3,4]),(0xffffffff00000000ffffffff00000000,7,[0,1,2,3,4]),(0xffff000000000000ffff,5,[0,2,1,3]),(0x33333333333333333333333333333333,6,[0,2,3,4,5]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,6,[0,1,4,3,5]),(0xff00ff00ff00ff00ff00ff00ff00ff,7,[1,0,2,4,5]),(0xffff0000ffff0000ffff0000ffff0000,6,[1,0,2,3,5]),(0x33330000333300003333000033330000,5,[0,2,3,5])]
theorem m21_Y : ∀ s ∈ m21_Z, SliceN false m21_R m21_T s := by
  unfold m21_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) m21_B m13_B m13_L rfl,mkSlice (w:=32) m21_B m6_B m6_L rfl,mkSlice (w:=0) m21_B m8_B m8_L rfl,mkSlice (w:=0) m21_B m11_B m11_L rfl,mkSlice (w:=0) m21_B m19_B m19_L rfl,mkSlice (w:=0) m21_B m9_B m9_L rfl,mkSlice (w:=16) m21_B m20_B m20_L rfl,mkSlice (w:=16) m21_B m1_B m1_L rfl,by simp⟩
def m21_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (7,[])) (RL (6,[]))) (RN (RL (2,[(1,2,3)])) (RL (0,[(1,2,4)])))) (RN (RN (RL (4,[])) (RL (0,[(1,0,3)]))) (RL (1,[])))) (RN (RN (RN (RL (3,[])) (RL (0,[]))) (RN (RL (2,[])) (RL (1,[(1,2,4)])))) (RN (RN (RL (5,[])) (RL (1,[(1,1,3)]))) (RL (0,[(1,1,2)])))))
def m21_t : Tabs := (14,28,m21_C.map (mkCut false m21_Z),(RN (RN (RN (RN (RN (RL (18,2)) (RL (6,36))) (RN (RL (49,52)) (RL (18,17)))) (RN (RN (RL (18,56)) (RL (3,34))) (RL (6,4)))) (RN (RN (RN (RL (49,33)) (RL (3,17))) (RN (RL (6,2)) (RL (3,2)))) (RN (RN (RL (5,33)) (RL (12,8))) (RL (3,1))))) (RN (RN (RN (RN (RL (12,4)) (RL (5,20))) (RN (RL (9,17)) (RL (18,20)))) (RN (RN (RL (5,17)) (RL (9,1))) (RL (5,4)))) (RN (RN (RN (RL (49,17)) (RL (3,33))) (RN (RL (3,10)) (RL (12,56)))) (RN (RN (RL (9,33)) (RL (12,2))) (RL (6,34)))))),(RN (RN (RN (RN (RL (18,33,17,3,2,49)) (RL (6,24,4,18,2,12))) (RN (RL (5,2,4,3,1,6)) (RL (5,56,4,49,1,12)))) (RN (RN (RL (5,24,20,9,1,12)) (RL (9,36,2,5,33,6))) (RL (12,1,8,5,4,9)))) (RN (RN (RN (RL (18,1,24,5,20,9)) (RL (9,4,8,5,1,12))) (RN (RL (12,33,2,5,36,3)) (RL (49,2,56,3,33,18)))) (RN (RN (RL (5,24,4,18,1,12)) (RL (49,2,48,3,33,18))) (RL (18,33,48,3,2,49))))))
theorem m21_W : TabsP false m21_R m21_T m21_t := ⟨cutsGoodT m21_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m21_D4 : BTree StP := BL []
theorem m21_I4 : LevelNT false m21_T 4 m21_D4 := levelEmpty
noncomputable def m21_G5x0:=[([w5,w0,w2,w167,w1,w4],[25,9,10,3,14,6,26,5,2,7,1,43])]
noncomputable def m21_D5:=(BL m21_G5x0)
set_option maxHeartbeats 0 in theorem m21_C5x0 : K false m21_T m21_t 4 m21_D4 m21_G5x0 = true := rfl
theorem m21_I5 : LevelNT false m21_T 5 m21_D5 := (LL m21_B m21_W m21_I4 m21_C5x0)
noncomputable def m21_G6x0:=[([w5,w0,w2,w21,w14,w1,w4],[3,5,8,1,9,6,14,2,7,4,43,33,44,0]),([w5,w7,w2,w14,w1,w4],[24,19,1,43,2,3,21,6,5,48,7,20,33,46,47]),([w5,w2,w17,w14,w1,w4],[9,8,1,5,16,3,4,27,13,53,44,29,32]),([w5,w0,w21,w17,w3,w1,w4],[10,9,1,17,7,11,3,14,4,2,8,30,43,44])]
noncomputable def m21_D6:=(BL m21_G6x0)
set_option maxHeartbeats 0 in theorem m21_C6x0 : K false m21_T m21_t 5 m21_D5 m21_G6x0 = true := rfl
theorem m21_I6 : LevelNT false m21_T 6 m21_D6 := (LL m21_B m21_W m21_I5 m21_C6x0)
noncomputable def m21_G7x0:=[([w5,w0,w2,w14,w1,w4],[29,21,7,2,1,40,11,14,22,4,3,56,39,55,0]),([w5,w0,w2,w21,w3,w1,w4],[5,10,3,43,1,18,4,13,6,15,2,7,8,45,36,31,32,50,0]),([w5,w0,w2,w3,w85,w4],[29,12,8,28,1,42,31,15,6,5,2,4,13,43,41]),([w5,w0,w7,w2,w3,w1,w4],[43,1,4,6,12,19,10,30,23,11,3,20,2,34,7,8,49,0]),([w5,w0,w2,w17,w3,w1,w4],[9,8,1,4,29,2,16,12,3,54,17,43,35,51,52,0])]
noncomputable def m21_D7:=(BL m21_G7x0)
set_option maxHeartbeats 0 in theorem m21_C7x0 : K false m21_T m21_t 6 m21_D6 m21_G7x0 = true := rfl
theorem m21_I7 : LevelNT false m21_T 7 m21_D7 := (LL m21_B m21_W m21_I6 m21_C7x0)
noncomputable def m21_G8x0:=[([w5,w0,w2,w3,w1,w4],[5,12,6,3,10,35,32,13,1,18,11,4,2,30,15,37,31,38,34,0])]
noncomputable def m21_D8:=(BL m21_G8x0)
set_option maxHeartbeats 0 in theorem m21_C8x0 : K false m21_T m21_t 7 m21_D7 m21_G8x0 = true := rfl
theorem m21_I8 : LevelNT false m21_T 8 m21_D8 := (LL m21_B m21_W m21_I7 m21_C8x0)
theorem m21_L : LowN false m21_R m21_T 9 := lowSearchT m21_B m21_I8 47 (rfl)
def m22_T : Nat := 0xeeeaece8eeeaece8eeeaece8eeeaece8
def m22_R : List Nat := [0,1,2,3,4]
def m22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,1,17)]
theorem m22_B : baseOK m22_T m22_R m22_E = true := rfl
def m22_Z : List SliceD := []
theorem m22_Y : ∀ s ∈ m22_Z, SliceN false m22_R m22_T s := by
  intro s hs; cases hs
def m22_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def m22_t : Tabs := (0,7,m22_C.map (mkCut false m22_Z),(RN (RN (RN (RL (3,1)) (RL (5,9))) (RN (RL (3,18)) (RL (10,18)))) (RN (RN (RL (5,12)) (RL (6,18))) (RL (6,20)))),(RN (RN (RL (6,1,4,3,2,5)) (RL (3,4,2,5,1,6))) (RL (5,2,4,3,1,6))))
theorem m22_W : TabsP false m22_R m22_T m22_t := ⟨cutsGoodT m22_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m22_D4 : BTree StP := BL []
theorem m22_I4 : LevelNT false m22_T 4 m22_D4 := levelEmpty
noncomputable def m22_G5x0:=[([w5,w0,w2,w3,w1],[2,6,1,7,3,4,5,8,10,9])]
noncomputable def m22_D5:=(BL m22_G5x0)
set_option maxHeartbeats 0 in theorem m22_C5x0 : K false m22_T m22_t 4 m22_D4 m22_G5x0 = true := rfl
theorem m22_I5 : LevelNT false m22_T 5 m22_D5 := (LL m22_B m22_W m22_I4 m22_C5x0)
theorem m22_L : LowN false m22_R m22_T 6 := lowSearchT m22_B m22_I5 48 (rfl)
def m23_T : Nat := 0xe8a8e888e8a8e888e8a8e888e8a8e888
def m23_R : List Nat := [0,1,2,3,4]
def m23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,5,21)]
theorem m23_B : baseOK m23_T m23_R m23_E = true := rfl
def m23_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,5,[0,1,2,3]),(0xffff0000ffff0000ffff0000ffff0000,5,[0,1,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,5,[0,1,3,4])]
theorem m23_Y : ∀ s ∈ m23_Z, SliceN false m23_R m23_T s := by
  unfold m23_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) m23_B m7_B m7_L rfl,mkSlice (w:=16) m23_B m4_B m4_L rfl,mkSlice (w:=4) m23_B m1_B m1_L rfl,by simp⟩
def m23_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def m23_t : Tabs := (3,8,m23_C.map (mkCut false m23_Z),(RN (RN (RN (RL (13,12)) (RL (13,5))) (RN (RL (14,10)) (RL (3,17)))) (RN (RN (RL (14,12)) (RL (3,18))) (RN (RL (14,6)) (RL (21,17))))),(RN (RN (RL (13,22,12,21,5,14)) (RL (3,12,10,13,1,14))) (RL (21,10,22,3,17,14))))
theorem m23_W : TabsP false m23_R m23_T m23_t := ⟨cutsGoodT m23_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m23_D5 : BTree StP := BL []
theorem m23_I5 : LevelNT false m23_T 5 m23_D5 := levelEmpty
noncomputable def m23_G6x0:=[([w5,w0,w2,w3,w1],[6,7,11,4,1,9,8,2,5,10,13,3,12,14])]
noncomputable def m23_D6:=(BL m23_G6x0)
set_option maxHeartbeats 0 in theorem m23_C6x0 : K false m23_T m23_t 5 m23_D5 m23_G6x0 = true := rfl
theorem m23_I6 : LevelNT false m23_T 6 m23_D6 := (LL m23_B m23_W m23_I5 m23_C6x0)
theorem m23_L : LowN false m23_R m23_T 7 := lowSearchT m23_B m23_I6 48 (rfl)
def m24_T : Nat := 0xe8e8e8a8e8e8e8a8e8e8e8a8e8e8e8a8
def m24_R : List Nat := [0,1,2,3,4]
def m24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14),(4,6,22)]
theorem m24_B : baseOK m24_T m24_R m24_E = true := rfl
def m24_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,5,[0,1,2,3])]
theorem m24_Y : ∀ s ∈ m24_Z, SliceN false m24_R m24_T s := by
  unfold m24_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) m24_B m4_B m4_L rfl,by simp⟩
def m24_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m24_t : Tabs := (1,0,m24_C.map (mkCut false m24_Z),RE,RE)
theorem m24_W : TabsP false m24_R m24_T m24_t := ⟨cutsGoodT m24_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m24_D4 : BTree StP := BL []
theorem m24_I4 : LevelNT false m24_T 4 m24_D4 := levelEmpty
noncomputable def m24_G5x0:=[([w5,w0,w2,w3,w1],[1])]
noncomputable def m24_D5:=(BL m24_G5x0)
set_option maxHeartbeats 0 in theorem m24_C5x0 : K false m24_T m24_t 4 m24_D4 m24_G5x0 = true := rfl
theorem m24_I5 : LevelNT false m24_T 5 m24_D5 := (LL m24_B m24_W m24_I4 m24_C5x0)
theorem m24_L : LowN false m24_R m24_T 6 := lowSearchT m24_B m24_I5 48 (rfl)
def m25_T : Nat := 0xeee8eae8eee8c8c8eee8eae8eee8c8c8
def m25_R : List Nat := [0,1,2,3,4,5]
def m25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,17,25),(4,5,21),(5,5,37)]
theorem m25_B : baseOK m25_T m25_R m25_E = true := rfl
def m25_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,6,[0,1,4,2,5]),(0xffff000000000000ffff000000000000,5,[0,1,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,7,[0,1,3,4,5]),(0xff00ff00ff00ff00ff00ff00ff00ff,6,[1,0,2,4,5]),(0xffff0000ffff0000ffff0000ffff,6,[0,1,2,5,3]),(0xffffffff00000000ffffffff,7,[1,0,4,2,3]),(0xffffffff00000000ffffffff00000000,7,[0,1,2,3,4])]
theorem m25_Y : ∀ s ∈ m25_Z, SliceN false m25_R m25_T s := by
  unfold m25_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=8) m25_B m22_B m22_L rfl,mkSlice (w:=48) m25_B m8_B m8_L rfl,mkSlice (w:=0) m25_B m23_B m23_L rfl,mkSlice (w:=0) m25_B m24_B m24_L rfl,mkSlice (w:=0) m25_B m14_B m14_L rfl,mkSlice (w:=0) m25_B m5_B m5_L rfl,mkSlice (w:=32) m25_B m9_B m9_L rfl,by simp⟩
def m25_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (1,[])) (RL (4,[]))) (RN (RL (2,[])) (RL (6,[])))) (RN (RN (RL (0,[])) (RL (5,[]))) (RL (3,[]))))
def m25_t : Tabs := (7,19,m25_C.map (mkCut false m25_Z),(RN (RN (RN (RN (RN (RL (21,17)) (RL (26,10))) (RL (37,5))) (RN (RL (21,20)) (RL (6,4)))) (RN (RN (RN (RL (21,5)) (RL (3,5))) (RL (6,34))) (RN (RL (41,33)) (RL (6,5))))) (RN (RN (RN (RN (RL (26,18)) (RL (25,17))) (RL (6,36))) (RN (RL (41,42)) (RL (3,2)))) (RN (RN (RL (6,10)) (RL (3,33))) (RN (RL (26,42)) (RL (26,24)))))),(RN (RN (RL (21,10,17,6,5,26)) (RL (21,42,20,41,17,6))) (RN (RL (21,42,20,41,5,26)) (RL (41,18,42,3,33,26)))))
theorem m25_W : TabsP false m25_R m25_T m25_t := ⟨cutsGoodT m25_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m25_D5 : BTree StP := BL []
theorem m25_I5 : LevelNT false m25_T 5 m25_D5 := levelEmpty
noncomputable def m25_G6x0:=[([w5,w0,w38,w3,w1,w4],[6,10,8,1,2,5,7,4,3,16,27,11,28,29])]
noncomputable def m25_D6:=(BL m25_G6x0)
set_option maxHeartbeats 0 in theorem m25_C6x0 : K false m25_T m25_t 5 m25_D5 m25_G6x0 = true := rfl
theorem m25_I6 : LevelNT false m25_T 6 m25_D6 := (LL m25_B m25_W m25_I5 m25_C6x0)
noncomputable def m25_G7x0:=[([w35,w5,w0,w2,w3,w1,w4],[4,8,9,7,5,29,1,15,2,3,28,10,20,21,27,0]),([w5,w0,w7,w2,w3,w1,w4],[4,8,7,30,6,3,2,12,1,14,27,11,22,23,24,25,20])]
noncomputable def m25_D7:=(BL m25_G7x0)
set_option maxHeartbeats 0 in theorem m25_C7x0 : K false m25_T m25_t 6 m25_D6 m25_G7x0 = true := rfl
theorem m25_I7 : LevelNT false m25_T 7 m25_D7 := (LL m25_B m25_W m25_I6 m25_C7x0)
noncomputable def m25_G8x0:=[([w5,w0,w2,w3,w1,w4],[19,6,2,3,4,26,5,17,22,9,1,18,21,24,13,20,23,25,0])]
noncomputable def m25_D8:=(BL m25_G8x0)
set_option maxHeartbeats 0 in theorem m25_C8x0 : K false m25_T m25_t 7 m25_D7 m25_G8x0 = true := rfl
theorem m25_I8 : LevelNT false m25_T 8 m25_D8 := (LL m25_B m25_W m25_I7 m25_C8x0)
theorem m25_L : LowN false m25_R m25_T 9 := lowSearchT m25_B m25_I8 47 (rfl)
def m26_T : Nat := 0xeee8eee8eee8eae8eee8eee8eee8eae8
def m26_R : List Nat := [0,1,2,3,4,5]
def m26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,10,26),(5,10,42)]
theorem m26_B : baseOK m26_T m26_R m26_E = true := rfl
def m26_Z : List SliceD := [(0xffffffff00000000ffffffff,7,[0,1,2,3,4])]
theorem m26_Y : ∀ s ∈ m26_Z, SliceN false m26_R m26_T s := by
  unfold m26_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) m26_B m9_B m9_L rfl,by simp⟩
def m26_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m26_t : Tabs := (1,0,m26_C.map (mkCut false m26_Z),RE,RE)
theorem m26_W : TabsP false m26_R m26_T m26_t := ⟨cutsGoodT m26_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m26_D6 : BTree StP := BL []
theorem m26_I6 : LevelNT false m26_T 6 m26_D6 := levelEmpty
noncomputable def m26_G7x0:=[([w5,w0,w2,w3,w1,w4],[1])]
noncomputable def m26_D7:=(BL m26_G7x0)
set_option maxHeartbeats 0 in theorem m26_C7x0 : K false m26_T m26_t 6 m26_D6 m26_G7x0 = true := rfl
theorem m26_I7 : LevelNT false m26_T 7 m26_D7 := (LL m26_B m26_W m26_I6 m26_C7x0)
theorem m26_L : LowN false m26_R m26_T 8 := lowSearchT m26_B m26_I7 47 (rfl)
def mtop_T : Nat := 0xffffffffffffffc0ffeeff00e0e00000
def mtop_R : List Nat := [0,1,2,3,4,5,6]
def mtop_E : List (Nat × Nat × Nat) := [(0,20,21),(1,20,22),(2,17,21),(3,32,40),(4,5,21),(5,8,40),(6,6,70)]
theorem mtop_B : baseOK mtop_T mtop_R mtop_E = true := rfl
def mtop_Z : List SliceD := [(0x55555555555555555555555555555555,10,[6,5,4,1,2,3]),(0x33333333333333333333333333333333,9,[4,6,5,3,0,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,9,[4,6,3,5,1,0]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,9,[6,4,5,3,2,1]),(0xff00ff00ff00ff00ff00ff00ff00ff,9,[4,6,5,2,1,0]),(0xff00ff0000000000ff00ff,7,[4,6,2,1,0]),(0x3030303030303030303030303030303,7,[6,5,3,4,0]),(0x88888888888888888888888888888888,7,[6,4,5,3,2]),(0x44444444444444444444444444444444,7,[6,4,5,3,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,8,[6,5,3,4,0,1]),(0x330033003300330033003300330033,6,[4,6,5,0,2]),(0x5050000050500000505000005050,5,[6,3,5,1]),(0x2020000020200000202000002020,4,[3,5,6]),(0x1010101010101010101010101010101,5,[6,3,5,4]),(0x4400440000000000440044,4,[2,4,6]),(0x1010000010100000101000001010,4,[3,5,6]),(0x8888000088880000888800008888,5,[6,3,5,2]),(0x80008000800080008000800080008,4,[4,5,6]),(0x202000002020000020200000202,4,[3,5,6])]
theorem mtop_Y : ∀ s ∈ mtop_Z, SliceN false mtop_R mtop_T s := by
  unfold mtop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) mtop_B m12_B m12_L rfl,mkSlice (w:=0) mtop_B m17_B m17_L rfl,mkSlice (w:=4) mtop_B m18_B m18_L rfl,mkSlice (w:=1) mtop_B m21_B m21_L rfl,mkSlice (w:=0) mtop_B m25_B m25_L rfl,mkSlice (w:=0) mtop_B m23_B m23_L rfl,mkSlice (w:=0) mtop_B m9_B m9_L rfl,mkSlice (w:=3) mtop_B m6_B m6_L rfl,mkSlice (w:=2) mtop_B m6_B m6_L rfl,mkSlice (w:=0) mtop_B m26_B m26_L rfl,mkSlice (w:=0) mtop_B m14_B m14_L rfl,mkSlice (w:=4) mtop_B m1_B m1_L rfl,mkSlice (w:=5) mtop_B m2_B m2_L rfl,mkSlice (w:=0) mtop_B m1_B m1_L rfl,mkSlice (w:=2) mtop_B m2_B m2_L rfl,mkSlice (w:=4) mtop_B m2_B m2_L rfl,mkSlice (w:=3) mtop_B m1_B m1_L rfl,mkSlice (w:=3) mtop_B m2_B m2_L rfl,mkSlice (w:=1) mtop_B m2_B m2_L rfl,by simp⟩
def mtop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RL (14,[])) (RL (0,[(0,0,1),(1,5,6)]))) (RL (0,[(1,2,5),(0,0,6),(1,1,7)]))) (RN (RN (RL (1,[(0,1,2),(1,0,6)])) (RL (1,[(0,0,4)]))) (RL (2,[(0,1,3)])))) (RN (RN (RN (RL (7,[])) (RL (3,[(1,0,1),(0,4,6)]))) (RL (3,[(0,0,2)]))) (RN (RL (3,[(1,1,3),(1,0,1)])) (RL (0,[(1,1,5),(1,0,6)]))))) (RN (RN (RN (RN (RL (13,[])) (RL (0,[(0,1,4),(1,0,6)]))) (RL (0,[(1,2,5),(1,0,2),(0,4,7)]))) (RN (RL (6,[(1,2,3)])) (RL (0,[(1,0,2)])))) (RN (RN (RN (RL (0,[(1,0,2),(0,6,3)])) (RL (0,[(1,2,5),(1,0,5)]))) (RL (2,[(1,4,5),(1,3,4)]))) (RN (RL (3,[(1,0,2)])) (RL (0,[(1,1,5)])))))) (RN (RN (RN (RN (RN (RL (5,[])) (RL (0,[(0,0,1),(1,0,1)]))) (RL (0,[(1,1,2),(0,0,6),(1,5,7)]))) (RN (RL (2,[(1,0,3)])) (RL (0,[(0,0,1),(1,2,6),(1,0,1)])))) (RN (RN (RN (RL (4,[(0,0,1),(1,6,2)])) (RL (0,[(0,2,3),(1,0,6)]))) (RL (0,[(1,2,5),(1,0,2)]))) (RN (RL (2,[(1,4,5)])) (RL (0,[(1,1,5),(1,0,1)]))))) (RN (RN (RN (RN (RL (9,[])) (RL (1,[(0,0,4),(1,1,6),(1,1,2)]))) (RL (0,[(0,2,3),(1,1,2)]))) (RN (RL (1,[(1,0,2)])) (RL (0,[(0,0,2)])))) (RN (RN (RN (RL (4,[(1,4,5),(0,0,6)])) (RL (0,[(0,2,4)]))) (RL (0,[(1,1,2),(1,0,2)]))) (RN (RL (1,[(0,0,4),(1,1,2)])) (RL (0,[(0,2,3),(1,1,2),(1,0,1)]))))))) (RN (RN (RN (RN (RN (RN (RL (12,[])) (RL (4,[(1,1,5),(1,2,3)]))) (RL (3,[(0,0,2),(1,1,6)]))) (RN (RN (RL (7,[(1,2,4)])) (RL (0,[(0,1,4)]))) (RL (9,[(1,4,5),(0,3,6)])))) (RN (RN (RN (RL (0,[])) (RL (0,[(0,0,4),(1,5,6)]))) (RL (1,[(0,0,4),(1,1,6)]))) (RN (RL (2,[(1,1,3)])) (RL (0,[(1,1,2),(1,0,2),(0,3,7)]))))) (RN (RN (RN (RN (RL (15,[])) (RL (0,[(1,1,4),(1,2,5)]))) (RL (3,[(1,1,2),(1,0,2)]))) (RN (RL (4,[(1,0,1)])) (RL (2,[(1,1,4)])))) (RN (RN (RN (RL (0,[(1,1,4),(0,3,6)])) (RL (0,[(0,2,4),(1,5,6)]))) (RL (0,[(1,1,5),(1,0,5),(1,0,1)]))) (RN (RL (8,[(1,2,4)])) (RL (1,[(0,0,4),(1,0,3)])))))) (RN (RN (RN (RN (RN (RL (18,[])) (RL (1,[(1,2,5),(0,4,6)]))) (RL (0,[(1,0,2),(0,4,6),(1,1,7)]))) (RN (RL (0,[(1,0,1)])) (RL (0,[(0,2,4),(1,2,5)])))) (RN (RN (RN (RL (4,[(0,0,1)])) (RL (0,[(1,1,5),(1,0,5)]))) (RL (0,[(1,2,5),(0,0,6)]))) (RN (RL (3,[(1,0,3)])) (RL (0,[(0,2,3),(1,0,6),(1,1,2),(1,0,1)]))))) (RN (RN (RN (RN (RL (1,[])) (RL (0,[(1,1,4),(1,0,2)]))) (RL (2,[(1,1,3),(0,2,6)]))) (RN (RL (3,[(1,1,2)])) (RL (0,[(0,1,2)])))) (RN (RN (RN (RL (0,[(0,0,2),(1,1,6)])) (RL (0,[(0,2,3),(1,5,6),(1,1,2)]))) (RL (0,[(1,1,2),(1,0,1)]))) (RN (RL (4,[(1,1,5),(0,0,6)])) (RL (0,[(0,0,1)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (16,[])) (RL (0,[(0,0,1),(1,5,6),(1,0,1)]))) (RL (4,[(1,1,5)]))) (RN (RN (RL (1,[(1,0,3)])) (RL (0,[(0,2,3)]))) (RL (2,[(0,1,3),(1,2,6)])))) (RN (RN (RN (RL (3,[])) (RL (0,[(0,0,4)]))) (RL (3,[(0,0,2),(1,3,6)]))) (RN (RL (1,[(1,1,2)])) (RL (0,[(0,1,2),(1,0,6)]))))) (RN (RN (RN (RN (RL (6,[])) (RL (0,[(1,1,4)]))) (RL (1,[(0,1,2),(1,3,6)]))) (RN (RL (1,[(1,2,5)])) (RL (0,[(0,2,3),(1,0,6),(1,0,1)])))) (RN (RN (RN (RL (2,[(1,0,2)])) (RL (0,[(0,2,3),(1,0,6),(1,1,2)]))) (RL (2,[(1,2,3)]))) (RN (RL (2,[(0,1,3),(1,6,0)])) (RL (0,[(0,0,2),(1,0,2)])))))) (RN (RN (RN (RN (RN (RL (17,[])) (RL (0,[(1,0,1),(0,5,6)]))) (RL (0,[(1,0,2),(0,4,6)]))) (RN (RL (3,[(1,0,1)])) (RL (1,[(1,1,4)])))) (RN (RN (RN (RL (2,[(1,0,1)])) (RL (0,[(0,2,4),(1,0,6)]))) (RL (0,[(0,2,3),(1,5,6)]))) (RN (RL (1,[(0,1,2)])) (RL (3,[(0,0,5),(1,6,1)]))))) (RN (RN (RN (RN (RL (10,[])) (RL (0,[(1,1,4),(1,1,2)]))) (RL (0,[(1,1,4),(1,0,2),(0,6,7)]))) (RN (RL (0,[(0,0,2),(1,5,6)])) (RL (2,[(1,2,4)])))) (RN (RN (RN (RL (0,[(1,1,2),(0,6,0)])) (RL (0,[(0,2,3),(1,1,6)]))) (RL (4,[(1,4,5),(1,0,4),(0,3,7),(1,2,8)]))) (RN (RL (3,[(1,2,4)])) (RL (0,[(1,0,2),(1,0,1)]))))))) (RN (RN (RN (RN (RN (RN (RL (11,[])) (RL (0,[(0,2,3),(1,0,1)]))) (RL (0,[(1,2,5),(1,0,6)]))) (RN (RN (RL (0,[(1,2,5)])) (RL (1,[(1,1,4),(1,1,2)]))) (RL (0,[(0,0,1),(1,2,6)])))) (RN (RN (RN (RL (4,[])) (RL (0,[(0,0,4),(1,1,6)]))) (RL (0,[(1,2,5),(1,1,2)]))) (RN (RL (0,[(1,0,2),(1,6,1)])) (RL (0,[(0,2,3),(1,2,5)]))))) (RN (RN (RN (RN (RL (2,[])) (RL (0,[(1,1,4),(1,0,5)]))) (RL (1,[(1,2,3)]))) (RN (RL (1,[(1,1,3)])) (RL (2,[(1,3,4)])))) (RN (RN (RN (RL (0,[(1,1,2)])) (RL (0,[(1,2,5),(1,0,2),(0,3,7)]))) (RL (0,[(1,0,5),(1,0,1)]))) (RN (RL (2,[(1,1,2)])) (RL (1,[(0,0,4),(1,0,2)])))))) (RN (RN (RN (RN (RN (RL (8,[])) (RL (0,[(0,2,3),(1,0,6),(1,2,5)]))) (RL (0,[(1,2,5),(1,1,6)]))) (RN (RL (0,[(1,0,5)])) (RL (1,[(1,1,4),(0,0,6)])))) (RN (RN (RN (RL (3,[(1,1,3)])) (RL (0,[(0,2,4),(1,1,6)]))) (RL (4,[(0,0,1),(1,3,6)]))) (RN (RL (4,[(1,4,5)])) (RL (0,[(0,0,2),(1,5,6),(1,0,2)]))))) (RN (RN (RN (RN (RL (5,[(1,1,4)])) (RL (0,[(1,1,4),(1,0,1)]))) (RL (3,[(1,2,3)]))) (RN (RL (1,[(1,0,1)])) (RL (0,[(0,0,2),(1,1,6),(1,0,2)])))) (RN (RN (RN (RL (2,[(1,1,5)])) (RL (0,[(1,3,5),(1,2,5)]))) (RL (2,[(1,4,5),(1,2,4)]))) (RN (RL (5,[(1,3,4)])) (RL (2,[(0,1,3),(1,4,6)])))))))))
def mtop_t : Tabs := (164,72,mtop_C.map (mkCut false mtop_Z),(RN (RN (RN (RN (RN (RN (RN (RL (70,69)) (RL (22,52))) (RL (21,69))) (RN (RL (21,20)) (RL (21,33)))) (RN (RN (RL (21,17)) (RL (70,34))) (RN (RL (22,20)) (RL (72,26))))) (RN (RN (RN (RN (RL (70,66)) (RL (96,65))) (RL (49,33))) (RN (RL (80,48)) (RL (72,65)))) (RN (RN (RL (40,34)) (RL (21,5))) (RN (RL (70,39)) (RL (80,52)))))) (RN (RN (RN (RN (RN (RL (40,48)) (RL (21,15))) (RL (40,33))) (RN (RL (96,66)) (RL (22,18)))) (RN (RN (RL (50,48)) (RL (40,26))) (RN (RL (22,28)) (RL (50,34))))) (RN (RN (RN (RN (RL (21,25)) (RL (21,39))) (RL (96,48))) (RN (RL (80,66)) (RL (72,13)))) (RN (RN (RL (80,64)) (RL (72,68))) (RN (RL (40,38)) (RL (80,24))))))) (RN (RN (RN (RN (RN (RN (RL (49,48)) (RL (21,52))) (RL (40,13))) (RN (RL (22,38)) (RL (96,32)))) (RN (RN (RL (70,38)) (RL (80,17))) (RN (RL (40,28)) (RL (96,33))))) (RN (RN (RN (RN (RL (72,25)) (RL (50,19))) (RL (21,38))) (RN (RL (21,13)) (RL (21,14)))) (RN (RN (RL (40,12)) (RL (80,20))) (RN (RL (21,37)) (RL (72,28)))))) (RN (RN (RN (RN (RN (RL (72,66)) (RL (70,67))) (RL (70,6))) (RN (RL (96,68)) (RL (40,52)))) (RN (RN (RL (40,24)) (RL (22,14))) (RN (RL (40,14)) (RL (70,15))))) (RN (RN (RN (RN (RL (21,28)) (RL (96,34))) (RL (70,14))) (RN (RL (49,17)) (RL (49,25)))) (RN (RN (RL (96,64)) (RL (21,68))) (RN (RL (80,68)) (RL (50,66)))))))),(RN (RN (RN (RN (RN (RN (RL (49,28,48,21,17,40)) (RL (49,14,33,21,18,40))) (RN (RL (22,68,20,70,38,80)) (RL (70,26,66,22,14,72)))) (RN (RN (RL (72,48,64,40,8,80)) (RL (40,68,32,72,12,96))) (RN (RL (49,68,32,21,17,96)) (RL (21,64,38,72,14,80))))) (RN (RN (RN (RL (70,48,68,50,38,96)) (RL (21,64,52,72,28,96))) (RN (RL (70,48,68,22,34,96)) (RL (40,64,32,72,28,96)))) (RN (RN (RL (22,69,28,70,14,21)) (RL (40,66,32,72,8,50))) (RL (72,48,64,40,24,96))))) (RN (RN (RN (RN (RL (70,25,66,21,14,72)) (RL (21,66,17,70,7,80))) (RN (RL (49,69,33,21,17,96)) (RL (72,33,64,40,14,70)))) (RN (RN (RL (40,66,34,72,8,96)) (RL (50,14,17,40,34,21))) (RN (RL (70,48,69,40,38,80)) (RL (21,66,17,70,38,80))))) (RN (RN (RN (RL (72,34,66,40,8,70)) (RL (22,68,20,70,6,21))) (RN (RL (96,28,68,40,48,72)) (RL (80,33,68,49,52,96)))) (RN (RN (RL (72,48,64,40,24,80)) (RL (21,66,17,70,20,72))) (RL (80,13,64,21,24,72)))))) (RN (RN (RN (RN (RN (RL (21,66,69,80,17,70)) (RL (80,37,68,21,48,96))) (RN (RL (50,68,48,70,34,21)) (RL (70,28,68,22,14,72)))) (RN (RN (RL (96,28,68,40,32,80)) (RL (21,66,17,70,6,80))) (RN (RL (80,28,48,21,17,40)) (RL (96,14,17,40,32,70))))) (RN (RN (RN (RL (70,17,66,21,6,80)) (RL (70,48,66,21,34,80))) (RN (RL (21,66,69,72,17,70)) (RL (21,66,16,70,5,80)))) (RN (RN (RL (96,14,68,40,32,70)) (RL (80,37,64,21,52,96))) (RL (50,14,18,40,34,22))))) (RN (RN (RN (RN (RL (21,66,68,80,17,70)) (RL (40,68,48,70,34,80))) (RN (RL (70,25,66,21,15,72)) (RL (49,14,33,22,17,40)))) (RN (RN (RL (49,28,48,21,25,40)) (RL (50,13,17,40,34,21))) (RL (21,66,17,70,37,50)))) (RN (RN (RN (RL (80,33,64,49,48,96)) (RL (21,66,17,70,14,80))) (RN (RL (50,68,48,70,34,80)) (RL (70,17,66,21,36,80)))) (RN (RN (RL (70,17,66,21,38,80)) (RL (40,68,48,70,8,96))) (RL (49,14,48,21,18,40))))))))
theorem mtop_W : TabsP false mtop_R mtop_T mtop_t := ⟨cutsGoodT mtop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def mtop_D4 : BTree StP := BL []
theorem mtop_I4 : LevelNT false mtop_T 4 mtop_D4 := levelEmpty
noncomputable def mtop_G5x0:=[([w32,w3,w1,w4,w24,w8],[7,2,3,8,1,16,42,10,262,74]),([w3,w1,w4,w66,w6,w24],[3,6,1,26,4,2,9,131,262,245]),([w12,w3,w1,w66,w6,w8],[3,1,8,9,15,2,4,41,26,262,242])]
noncomputable def mtop_D5:=(BL mtop_G5x0)
set_option maxHeartbeats 0 in theorem mtop_C5x0 : K false mtop_T mtop_t 4 mtop_D4 mtop_G5x0 = true := rfl
theorem mtop_I5 : LevelNT false mtop_T 5 mtop_D5 := (LL mtop_B mtop_W mtop_I4 mtop_C5x0)
noncomputable def mtop_G6x0:=[([w2,w3,w276,w1,w4,w6],[7,14,8,3,15,21,4,247,2,5,16,12,246,74,237]),([w7,w3,w1,w13,w114,w6],[23,13,19,42,1,8,9,41,246,4,2,3,45,14,252]),([w0,w12,w2,w3,w4,w34,w6],[38,13,21,5,1,7,40,8,48,268,250,261]),([w0,w2,w3,w9,w24,w8],[13,23,7,8,1,42,237,2,48,240,75,73]),([w0,w3,w1,w13,w67,w6,w8],[13,9,25,8,5,1,20,3,4,41,240,73,75,242]),([w12,w32,w3,w10,w4,w6],[6,7,26,8,1,16,3,36,2,237,242]),([w12,w132,w3,w10,w4,w6],[6,7,14,8,1,16,36,73,2,237,74]),([w0,w12,w2,w58,w9,w6,w8],[1,9,13,23,5,21,24,4,10,75,293,262,242]),([w0,w12,w2,w50,w9,w6,w8],[31,9,1,15,2,5,17,21,24,10,73,283,240,261]),([w12,w3,w1,w20,w13,w6,w8],[3,5,8,1,9,21,73,4,41,240,75])]
noncomputable def mtop_G6x1:=[([w0,w12,w2,w50,w55,w4,w6],[38,19,3,21,5,1,9,2,48,32,20,258,261,73,76]),([w2,w46,w76,w4,w6,w11],[79,18,23,14,11,16,13,6,76,39,54,74]),([w0,w12,w2,w3,w18,w6,w8],[38,13,7,1,5,32,21,8,48,4,10,261,73]),([w12,w3,w20,w13,w9,w6],[6,75,4,73,9,13,8,74,26,28,240]),([w49,w3,w1,w4,w89,w6],[73,23,2,55,247,13,4,5,3,12,21,81]),([w248,w3,w1,w4,w66,w6],[13,6,49,28,41,8,15,4,287,54,244,245]),([w7,w3,w1,w66,w6,w8],[13,23,9,8,16,41,244,3,4,49,21,75,166,278,0]),([w12,w2,w3,w20,w9,w6,w8],[7,1,2,15,13,8,5,4,21,10,73,75,240]),([w0,w3,w1,w4,w307,w6],[75,47,28,1,20,13,8,23,240,3,12,32]),([w0,w12,w3,w13,w9,w6,w8],[13,9,1,21,5,8,4,73,41,240,75]),([w0,w3,w27,w4,w62,w6],[75,3,28,20,27,8,6,7,23,1,4,2,39,11,78]),([w49,w3,w82,w1,w4,w6],[13,19,23,8,21,1,4,49,5,12,2,246,3,247,252])]
noncomputable def mtop_G6x2:=[([w0,w12,w2,w4,w37,w6],[38,28,6,5,1,10,239,9,237,2,73,76]),([w73,w2,w14,w10,w4,w6],[13,6,14,1,9,2,247,16,36,3,15,242,74]),([w74,w2,w14,w10,w4,w6],[14,6,2,13,1,9,3,16,247,50,5,15,246]),([w3,w1,w285,w4,w6],[73,75,16,15,3,4,1,13,12,87,85]),([w12,w32,w3,w4,w9,w6],[6,7,13,8,1,26,4,10,2,237,242]),([w0,w12,w2,w3,w9,w24,w8],[6,1,7,13,23,21,5,4,42,73,191,262]),([w12,w134,w3,w4,w9,w6],[6,7,13,8,26,1,4,10,2,237,74,73])]
noncomputable def mtop_G6x3:=[([w2,w14,w10,w4,w6,w24],[31,14,1,9,2,3,15,16,5,6,240,284]),([w0,w2,w3,w1,w98,w24,w8],[13,19,7,23,42,1,2,76,3,4,73,240]),([w0,w2,w58,w1,w4,w24,w8],[13,9,23,21,1,19,8,42,20,3,76,73,262]),([w49,w14,w1,w10,w4,w6],[3,6,5,12,2,1,13,16,247,36,242]),([w12,w14,w10,w4,w13,w6],[6,3,8,13,15,5,20,9,1,14,41,2,243,240]),([w0,w12,w2,w3,w110,w4,w6],[38,19,40,7,1,21,2,3,8,48,20,73,76,272,237]),([w32,w3,w1,w4,w6,w24],[26,7,3,15,16,237,4,2,1,74,17,247,0]),([w0,w12,w2,w3,w34,w6],[38,13,7,40,1,21,250,48,5,73,268,8,76,261]),([w0,w12,w2,w19,w4,w6,w8],[38,7,1,13,5,19,50,48,20,10,73,261]),([w2,w3,w1,w29,w4,w24,w8],[3,7,20,8,6,50,5,42,237,0]),([w0,w2,w58,w4,w9,w6,w24],[13,9,6,15,4,24,74,75,73,245,262]),([w12,w3,w1,w4,w66,w6],[6,3,8,1,26,4,15,9,41,2,242,243,0]),([w12,w32,w3,w1,w4,w6,w8],[7,3,1,8,15,2,4,10,74,242,237,0]),([w2,w3,w1,w4,w302,w6],[7,32,14,4,17,237,19,3,245,5,12,74,85])]
noncomputable def mtop_D6:=(BN (BN (BL mtop_G6x0) (BL mtop_G6x1)) (BN (BL mtop_G6x2) (BL mtop_G6x3)))
set_option maxHeartbeats 0 in theorem mtop_C6x0 : K false mtop_T mtop_t 5 mtop_D5 mtop_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C6x1 : K false mtop_T mtop_t 5 mtop_D5 mtop_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C6x2 : K false mtop_T mtop_t 5 mtop_D5 mtop_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C6x3 : K false mtop_T mtop_t 5 mtop_D5 mtop_G6x3 = true := rfl
theorem mtop_I6 : LevelNT false mtop_T 6 mtop_D6 := (LN (LN (LL mtop_B mtop_W mtop_I5 mtop_C6x0) (LL mtop_B mtop_W mtop_I5 mtop_C6x1)) (LN (LL mtop_B mtop_W mtop_I5 mtop_C6x2) (LL mtop_B mtop_W mtop_I5 mtop_C6x3)))
noncomputable def mtop_G7x0:=[([w0,w12,w2,w3,w52,w4,w6],[38,268,19,13,7,5,40,50,250,1,8,48,14,73,76,261,0]),([w0,w12,w2,w3,w19,w4,w6],[75,9,6,16,8,14,36,38,74,239,48,237]),([w0,w12,w2,w3,w4,w18,w6],[75,10,9,4,38,13,239,48,74,8,73,0]),([w5,w0,w3,w1,w13,w114,w6],[73,23,2,3,9,42,41,25,4,246,8,45,75,240,0]),([w7,w32,w3,w1,w4,w6,w8],[73,38,31,1,2,7,15,17,4,3,10,21,244,76,237,0]),([w0,w12,w3,w4,w13,w9,w6],[73,6,75,13,9,8,4,2,74,41,240,243,0]),([w0,w2,w3,w4,w67,w6,w11],[240,7,27,23,14,37,8,4,281,64,13,1,5,2,18]),([w12,w2,w14,w10,w4,w6],[74,9,10,15,14,3,6,31,1,8,2,5,16,284,242,272,0]),([w5,w0,w3,w1,w13,w34,w6],[257,29,1,9,18,13,8,11,5,21,2,3,40,249,250,75,73]),([w12,w2,w3,w1,w4,w89,w6],[245,6,3,19,7,5,8,14,4,23,237,2,12,0]),([w0,w74,w2,w3,w4,w9,w6],[83,6,13,9,23,2,4,1,43,21,237,238])]
noncomputable def mtop_G7x1:=[([w0,w250,w2,w3,w4,w25,w6],[73,6,7,1,5,237,28,2,4,8,3,10,242,83]),([w5,w0,w2,w3,w77,w25,w6],[237,34,1,6,35,7,2,15,10,4,17,25,51,3,73,79,243]),([w5,w0,w23,w3,w4,w25,w6],[237,35,6,1,34,7,2,15,11,4,26,5,21,17,24,3,243]),([w0,w12,w2,w3,w1,w98,w6,w8],[13,19,7,1,21,5,24,3,4,10,76,295,273,237,0]),([w0,w2,w3,w1,w4,w24,w8],[31,240,9,23,1,2,20,8,42,48,5,3,19,76,73,213,237,0]),([w0,w12,w2,w3,w4,w9,w6,w8],[13,7,1,10,2,8,15,4,73,21,75,240,0]),([w0,w7,w2,w3,w1,w18,w6,w8],[38,13,7,1,2,10,20,21,5,17,3,4,255,73,0]),([w12,w32,w3,w1,w4,w6],[74,7,26,10,6,3,8,16,171,2,4,1,242,15,237,0]),([w0,w7,w2,w50,w55,w1,w4,w6],[19,3,38,21,5,36,4,2,9,1,17,20,73,76,270,255,0]),([w0,w2,w3,w4,w315,w25,w6],[28,31,6,237,5,9,2,18,10,242,1,4,8,3,73]),([w0,w2,w3,w4,w9,w6,w24],[237,43,4,7,2,1,13,23,6,240,26,5,73,0]),([w0,w12,w2,w3,w10,w4,w6,w24],[14,9,15,74,24,6,75,16,246,208,239,121,294]),([w0,w7,w3,w1,w13,w9,w6,w8],[13,9,41,26,1,21,73,5,20,3,4,75,274,0]),([w0,w7,w2,w3,w25,w6,w8],[73,14,15,7,4,237,2,5,45,21,17,3])]
noncomputable def mtop_G7x2:=[([w2,w3,w1,w29,w4,w6,w24],[31,12,6,7,2,247,16,5,4,237,14,3,17,74,190,277,0]),([w0,w7,w2,w50,w1,w9,w6,w8],[31,9,16,2,10,1,21,24,5,17,3,4,30,73,255,0]),([w2,w3,w1,w46,w4,w6,w16],[73,7,2,54,14,237,5,16,8,1,12,6]),([w2,w3,w1,w46,w4,w9,w6],[79,10,73,3,4,9,2,76,6,237,74]),([w2,w3,w27,w46,w4,w6,w11],[79,44,24,13,6,9,11,4,14,16,23,76,42,265,74,279,0]),([w2,w3,w1,w46,w4,w6,w11],[79,3,12,2,4,9,237,16,76,39,74,73]),([w5,w0,w2,w1,w19,w34,w6],[237,29,18,1,7,2,35,16,11,5,17,13,3,39,93,250,76]),([w5,w2,w3,w1,w111,w34,w6],[237,29,35,18,2,7,1,14,11,5,17,13,3,40,39,255,73,250]),([w7,w2,w3,w1,w181,w4,w6],[3,12,74,7,21,2,237,4,23,17,14,5,16,246,97,82]),([w7,w2,w3,w1,w180,w4,w6],[73,83,23,9,4,12,2,16,22]),([w2,w3,w1,w4,w20,w6,w24],[240,7,32,3,6,43,74,4,28,5,23,19,17,81,75,82]),([w73,w2,w3,w1,w4,w20,w6],[73,6,83,9,4,13,19,3,30,74,240,82,247]),([w7,w2,w3,w1,w20,w9,w6,w8],[4,7,10,2,19,1,30,5,3,21,83,73,77,0]),([w74,w2,w3,w1,w4,w20,w6],[83,21,4,9,2,23,3,238,43,74]),([w0,w2,w58,w1,w4,w98,w6],[10,81,23,4,9,2,252,74,24,8,76,273]),([w0,w2,w58,w1,w4,w6,w24],[76,4,12,42,23,9,3,16,81,74,8,252,121,0]),([w0,w12,w2,w1,w4,w39,w6],[73,6,1,9,5,24,28,237,2,8,3,10,80,76,242]),([w0,w2,w1,w86,w4,w6,w16],[239,5,11,22,4,40,9,1,17,14,24,6,16,78,240]),([w0,w2,w27,w76,w4,w6,w11],[75,24,4,18,9,13,6,16,74,39,265,76,79,121,0])]
noncomputable def mtop_G7x3:=[([w7,w3,w1,w20,w13,w9,w6],[75,6,4,73,43,3,26,28,9,83,74,238,0]),([w0,w12,w2,w58,w4,w9,w6],[75,10,5,4,13,9,24,239,74,6,15,231,0]),([w0,w12,w2,w10,w4,w6,w16],[237,54,24,23,9,5,19,6,1,239,2,14,40,75]),([w0,w2,w27,w1,w4,w39,w6],[6,3,237,5,11,14,9,2,4,10,18,8,242,1,73,76]),([w0,w12,w2,w58,w1,w4,w6,w8],[1,9,13,19,21,5,252,20,3,4,10,276,76,273,0]),([w0,w12,w2,w50,w1,w4,w6,w8],[31,9,1,19,21,5,2,17,15,20,3,10,73,283,252,240,0]),([w12,w3,w1,w4,w20,w13,w6],[75,73,6,4,9,3,8,2,41,74,240,245,0]),([w12,w2,w3,w82,w1,w4,w6],[246,19,3,42,5,7,4,2,23,14,74,8,12,21,237,292,0]),([w7,w2,w3,w1,w4,w184,w6],[73,32,2,7,28,4,5,6,22,23,19,239,47,46,30,82,76]),([w7,w2,w3,w1,w4,w185,w6],[74,3,7,14,17,46,238,2,32,4,31,5,12,23,21,82,76]),([w0,w12,w2,w19,w4,w6],[75,9,10,38,15,13,74,8,6,16,14,48,239,237,0])]
noncomputable def mtop_G7x4:=[([w0,w3,w1,w13,w9,w6,w15,w8],[13,9,25,1,20,5,49,4,3,88,18,51,29,76,240,0]),([w0,w2,w3,w25,w6,w15,w8],[31,237,18,1,5,2,24,4,9,11,15,240,3,77]),([w7,w3,w82,w1,w4,w13,w6],[23,246,4,50,26,9,3,20,1,49,131,17,252,0]),([w12,w2,w3,w1,w29,w4,w6,w8],[3,7,20,10,2,23,8,5,4,50,237,75,242,0]),([w5,w48,w3,w1,w4,w62,w6],[75,3,43,1,20,17,32,4,238,27,83]),([w0,w2,w3,w58,w1,w4,w6,w24],[23,9,14,16,42,8,74,81,6,12,76,121,73]),([w0,w7,w3,w1,w4,w62,w6],[75,3,28,23,20,238,1,6,32,13,12,83]),([w5,w0,w3,w10,w4,w62,w6],[259,39,7,1,20,28,2,15,6,27,3,238,8,33,73]),([w5,w0,w3,w1,w4,w308,w6],[245,6,4,1,28,5,22,8,3,20,15,25,238,2,26,9]),([w5,w239,w3,w1,w4,w62,w6],[75,3,17,20,12,1,15,27,4,9,11,42,259,245,83])]
noncomputable def mtop_G7x5:=[([w0,w2,w3,w1,w4,w67,w6,w8],[30,25,7,13,5,8,1,4,2,11,3,18,73,242,240,0]),([w0,w2,w3,w9,w15,w11,w8],[237,31,42,5,48,11,30,2,8,1,64,18,240,37,3,29]),([w0,w49,w3,w1,w4,w6,w16],[73,8,22,19,6,5,12,267,4,15,2,239,81]),([w0,w49,w3,w1,w4,w9,w6],[75,41,17,4,3,73,74,1,43,6,238,274,243]),([w0,w49,w3,w1,w4,w6,w11],[75,3,12,17,1,19,238,23,13,6,81]),([w0,w2,w1,w76,w4,w142,w6],[79,10,4,9,2,18,70,74,6,8,76,44,252,265,273]),([w5,w0,w3,w1,w66,w6,w8],[73,49,3,9,5,25,21,8,4,29,15,244,75,271,0]),([w5,w3,w1,w111,w139,w4,w6],[237,34,29,35,18,2,7,19,39,75,17,3,40,11,255,74,250]),([w7,w3,w1,w4,w66,w6],[6,13,54,1,26,131,4,41,17,15,7,242,3,49,251,244,99,75,166,278,0]),([w0,w12,w3,w1,w4,w13,w6,w8],[13,1,9,21,8,5,2,20,73,3,4,41,240,81,76,0]),([w2,w3,w1,w46,w4,w142,w6],[79,10,4,2,3,38,76,56,6,241,74,237,265]),([w5,w0,w3,w10,w4,w90,w6],[78,6,49,1,8,41,3,15,9,27,20,26,246,73,258]),([w5,w0,w3,w1,w34,w323,w6],[29,250,11,18,8,1,13,9,20,2,5,21,249,3,40])]
noncomputable def mtop_G7x6:=[([w0,w12,w2,w3,w55,w4,w6,w8],[38,13,7,1,19,21,5,2,8,48,32,20,3,4,10,73,75,0]),([w0,w2,w50,w1,w9,w6,w15,w8],[31,9,25,16,30,1,5,2,4,3,18,29,77,240,264,255]),([w0,w3,w1,w4,w90,w6,w15],[79,29,13,51,78,49,6,17,1,3,4,26,15,18,20,5,244]),([w12,w2,w3,w1,w4,w20,w6,w8],[7,3,2,15,8,10,4,5,73,21,74,81,240,0]),([w0,w3,w1,w4,w13,w6,w24],[75,240,23,9,13,28,1,20,3,6,8,26,0]),([w0,w3,w27,w4,w13,w6,w11],[75,4,28,1,240,9,23,13,20,8,2,0]),([w5,w0,w1,w4,w13,w37,w6],[6,1,18,8,249,5,28,22,41,25,9,243,2,73,75]),([w5,w3,w1,w4,w115,w143,w6],[237,34,35,6,18,2,7,10,4,75,17,3,24,243,74]),([w7,w32,w3,w1,w10,w4,w6],[26,6,7,2,237,16,74,36,242,1,81,0]),([w7,w132,w3,w1,w10,w4,w6],[73,6,237,2,14,7,1,16,12,36,74,81,0])]
noncomputable def mtop_G7x7:=[([w7,w2,w3,w1,w4,w114,w6],[31,30,42,5,19,2,1,252,10,15,7,4,17,3,246,80,0]),([w12,w2,w3,w29,w4,w9,w6],[6,13,5,237,24,8,1,76,4,10,2,74,0]),([w7,w2,w3,w1,w4,w190,w6],[73,83,23,4,9,19,3,2,30]),([w12,w2,w3,w4,w20,w9,w6],[73,6,7,5,8,4,13,2,10,75,74,81,240,237,76,268,0]),([w7,w3,w1,w4,w89,w13,w6],[73,23,4,21,3,9,17,45,245,2,26,6,82,238,0]),([w0,w3,w1,w4,w13,w67,w6],[75,6,13,9,8,1,242,11,4,3,26,74,41,73,240,0]),([w5,w0,w1,w4,w143,w37,w6],[237,34,18,1,6,2,5,9,13,11,4,10,17,75,3,24,243]),([w5,w0,w2,w4,w25,w37,w6],[237,34,18,1,6,35,2,7,5,11,24,10,17,73,243]),([w5,w0,w2,w3,w25,w18,w6],[237,34,35,6,1,7,2,5,11,4,10,17,76,3,45,73,243]),([w49,w3,w14,w1,w4,w6],[8,22,41,34,4,131,15,13,1,6,247,5,16,12,242,42,49,290,99,246,0]),([w0,w7,w2,w3,w1,w4,w34,w6],[38,13,21,5,40,2,1,17,7,3,269,250,255,0]),([w0,w3,w1,w4,w62,w6,w15],[75,3,28,27,20,32,240,1,6,12,51,245,0])]
noncomputable def mtop_G7x8:=[([w0,w7,w2,w1,w26,w16,w8],[73,7,22,4,15,13,244,2,239,17,5,86]),([w2,w3,w1,w46,w10,w4,w6],[79,73,14,6,9,36,16,2,237,12,76,74]),([w2,w3,w1,w46,w76,w4,w6],[78,6,12,9,11,16,76,239,36,54,279,74]),([w5,w0,w2,w10,w9,w16,w8],[237,29,6,1,9,4,2,5,30,25,16,17,77,22]),([w5,w0,w23,w10,w4,w6,w16],[78,20,17,15,25,37,5,24,9,1,258,237]),([w5,w0,w2,w1,w59,w16,w8],[29,6,1,237,9,5,2,18,25,16,17,3,40,77,241]),([w5,w0,w2,w1,w34,w6,w16],[33,237,24,8,5,11,1,35,2,9,18,60,14,249,77]),([w12,w3,w14,w1,w4,w13,w6],[6,8,23,243,5,20,13,9,4,26,42,2,246,240,0]),([w2,w3,w1,w86,w179,w4,w6],[78,34,6,7,11,239,36,16,5,3,1,12,280,74]),([w2,w3,w1,w10,w179,w4,w6],[73,6,237,2,14,7,5,1,16,12,36,74])]
noncomputable def mtop_G7x9:=[([w2,w3,w14,w1,w4,w6,w24],[7,23,14,8,6,16,31,247,240,5,2,42,12,74,0]),([w12,w2,w3,w14,w4,w9,w6],[6,7,8,31,26,15,1,5,242,2,237,4,42,10,74]),([w7,w3,w1,w174,w4,w6],[75,73,17,15,3,16,4,1,12,82,99]),([w0,w3,w1,w86,w4,w13,w6],[75,6,28,5,2,13,20,1,9,242,27,3,26,36,73,239,240]),([w49,w3,w1,w29,w4,w6],[75,73,4,17,12,23,16,3,99]),([w7,w14,w1,w10,w4,w13,w6],[6,3,8,13,20,5,243,9,4,1,26,2,36,242,258,0]),([w0,w7,w2,w1,w4,w37,w6],[28,38,6,5,237,2,10,239,73,9,1,76,0]),([w0,w7,w2,w1,w39,w6,w8],[73,14,15,7,13,237,2,5,45,21,17,3,16]),([w5,w0,w2,w1,w4,w312,w6],[237,34,6,1,2,9,15,10,11,242,5,12,77,90,80]),([w5,w0,w2,w1,w77,w39,w6],[237,34,1,6,7,2,15,10,4,3,17,25,51,12,79,73,243]),([w5,w0,w2,w1,w4,w37,w6],[237,34,18,1,6,2,5,9,13,11,24,10,17,90,77,84,243]),([w5,w0,w2,w1,w37,w6,w8],[33,237,1,34,5,8,7,18,35,2,29,24,25,13,77,264]),([w5,w0,w2,w1,w18,w37,w6],[237,34,18,1,6,2,5,9,3,4,11,10,17,24,74,76,243]),([w5,w0,w2,w19,w4,w25,w6],[237,34,35,6,1,7,2,5,11,24,10,17,73,45,76,243]),([w5,w0,w23,w1,w4,w39,w6],[237,34,6,1,7,2,15,11,3,4,26,5,21,17,24,75,243])]
noncomputable def mtop_G7x10:=[([w0,w2,w1,w39,w6,w15,w8],[31,237,18,1,5,2,24,16,9,11,15,240,3,77]),([w0,w49,w3,w1,w4,w6,w8],[73,49,13,2,21,5,19,244,15,3,4,17,41,274,81]),([w2,w3,w1,w4,w9,w188,w6],[73,6,7,5,3,1,2,237,4,26,10]),([w0,w12,w2,w3,w9,w6,w8],[237,38,5,13,24,7,1,23,21,2,8,4,10,75,197,0]),([w0,w73,w2,w3,w10,w4,w6],[73,83,6,19,9,2,14,5,36,8,237,0]),([w0,w74,w2,w3,w10,w4,w6],[83,19,6,9,23,14,50,1,2,237,8,3,238,0]),([w0,w12,w2,w3,w4,w59,w6],[73,6,7,1,5,28,10,237,24,13,2,8,242]),([w0,w81,w2,w3,w4,w9,w6],[73,6,83,13,9,2,5,4,43,8,10,237]),([w0,w7,w2,w3,w1,w34,w6],[13,38,237,21,5,40,2,17,7,255,1,3,80,76,86,269,250,0])]
noncomputable def mtop_G7x11:=[([w81,w2,w14,w1,w10,w4,w6],[34,6,3,5,247,9,1,16,13,2,242,12,36,74]),([w49,w3,w1,w4,w20,w6],[73,6,49,13,5,17,4,75,3,15,19,43,81,82,238,0]),([w0,w2,w3,w1,w4,w98,w6,w24],[23,9,3,4,24,74,81,76,240,73,0]),([w5,w0,w2,w14,w1,w110,w4,w6],[29,19,13,2,18,21,9,5,8,20,263,86,75]),([w5,w0,w3,w4,w62,w9,w6],[6,1,13,7,8,238,15,21,33,25,26,245,2,43,4,73]),([w5,w162,w2,w3,w1,w87,w6],[237,53,6,19,1,2,7,15,3,5,11,17,4,12,238,75]),([w5,w48,w2,w3,w1,w87,w6],[237,53,6,19,1,2,7,15,3,5,11,17,4,12,238,75]),([w0,w7,w2,w3,w1,w110,w4,w6],[38,19,21,5,40,2,1,8,7,263,20,86,80,76,237,0]),([w0,w2,w1,w26,w15,w16,w8],[7,22,31,25,4,6,17,1,88,5,18,2,11,15,20,51,14,3,73,237,239]),([w2,w3,w1,w4,w67,w188,w6],[6,35,7,30,14,74,10,11,5,4,1,242,3,75,79,80,281,264,237]),([w0,w12,w2,w3,w4,w40,w6],[38,28,4,7,10,1,239,5,6,237,2,8,73,76,0]),([w0,w12,w2,w3,w4,w25,w6],[73,6,7,1,5,237,28,2,4,8,3,10,242,76]),([w5,w0,w94,w3,w1,w87,w6],[237,53,6,1,7,2,15,14,11,3,5,16,17,4,12,238]),([w5,w0,w23,w3,w1,w87,w6],[237,53,6,20,1,2,7,15,3,11,5,17,4,12,238])]
noncomputable def mtop_G7x12:=[([w0,w2,w1,w4,w37,w6,w15],[28,237,4,18,2,5,1,11,29,6,3,254,76]),([w0,w7,w2,w1,w19,w4,w6,w8],[38,13,19,5,7,2,10,39,1,20,73,83,255,0]),([w0,w2,w3,w1,w178,w34,w6],[237,29,18,1,7,2,11,13,8,5,255,3,40,39,75,78,250]),([w12,w2,w3,w14,w1,w4,w6,w8],[7,8,23,10,2,20,13,5,4,19,21,1,252,74,240,272,237]),([w3,w1,w46,w4,w13,w6],[73,76,4,20,6,3,9,23,2,26,0]),([w5,w0,w3,w1,w139,w34,w6],[237,29,35,19,18,2,7,1,5,11,17,13,3,40,39,75,255,250]),([w12,w2,w3,w10,w4,w20,w6],[73,6,7,5,28,1,268,2,19,74,8,36]),([w81,w2,w3,w1,w4,w20,w6],[73,6,83,9,4,43,19,2,3,74,240,247]),([w7,w3,w1,w20,w13,w6,w8],[73,15,3,9,19,17,45,4,21,1,244,41,75,238,0]),([w2,w1,w46,w76,w4,w6],[79,10,4,9,11,3,12,6,16,76,74,54,18,239,241,0]),([w73,w2,w3,w14,w1,w4,w6],[8,6,7,23,14,247,13,16,5,30,42,242,74,0]),([w74,w2,w3,w14,w1,w4,w6],[8,7,23,14,42,4,1,247,2,16,13,5,12,21,246,74,237,0]),([w0,w49,w3,w1,w10,w4,w6],[75,73,6,19,12,17,36,1,83,239,74,238,250,0]),([w2,w3,w1,w46,w4,w6,w8],[73,38,31,5,39,7,2,20,23,3,4,1,17,10,237,76]),([w0,w2,w1,w4,w187,w37,w6],[237,34,18,1,6,5,17,11,3,4,2,10,9,75,24,243]),([w5,w2,w1,w4,w115,w37,w6],[237,34,18,2,1,6,7,10,5,11,24,13,17,89,73,243])]
noncomputable def mtop_G7x13:=[([w7,w2,w14,w10,w4,w9,w6],[6,13,237,1,2,9,26,3,10,136,74,5,0]),([w7,w2,w14,w10,w4,w6,w11],[247,13,14,1,39,2,9,15,16,258,5,3,74,113,101,0]),([w12,w2,w3,w29,w10,w4,w6],[6,14,5,3,237,16,8,2,9,1,242,36,74,76,0]),([w0,w12,w2,w3,w1,w4,w24,w8],[13,19,6,1,7,21,5,23,20,3,4,42,73,178,0]),([w12,w2,w3,w10,w112,w4,w6],[73,6,7,5,14,16,237,2,50,8,74,0]),([w0,w12,w2,w3,w10,w4,w6,w8],[7,1,21,19,2,5,8,3,73,15,20,10,237,272,240,239,0]),([w12,w2,w3,w4,w9,w116,w6],[6,7,4,26,237,2,10,8,5,13,74,73,0]),([w0,w12,w2,w3,w22,w4,w6,w8],[38,13,7,1,19,5,50,8,48,32,20,4,10,73,261,0]),([w81,w2,w3,w1,w112,w4,w6],[73,6,83,16,9,12,2,247,3,50,74,81]),([w48,w2,w3,w27,w4,w6,w11],[75,9,4,19,13,23,14,240,27,8,2,76,79]),([w0,w2,w3,w1,w4,w6,w326],[83,13,19,23,9,12,1,240,3,6,81]),([w0,w254,w3,w1,w4,w6,w24],[240,7,23,1,6,20,3,12,81,4,19,247,74,217]),([w0,w2,w3,w10,w4,w6,w24],[237,19,7,1,14,2,23,240,6,5,3,8,48,73,0]),([w0,w12,w2,w3,w4,w9,w6,w24],[13,6,9,24,15,74,76,4,245,226,73,0]),([w0,w2,w3,w1,w4,w6,w325],[83,9,240,23,13,19,1,12,3,6,8,81]),([w7,w134,w3,w1,w4,w9,w6],[73,6,237,2,7,26,1,3,4,10,81,0]),([w0,w2,w3,w86,w4,w6,w11],[240,7,27,23,14,39,22,8,11,5,16,78,1,6,2,75,280,121]),([w0,w23,w3,w27,w4,w6,w11],[79,3,19,27,240,23,7,6,1,20,8,2,14,74]),([w73,w2,w3,w1,w4,w116,w6],[73,6,83,4,9,2,13,237,3,12,10,74,81]),([w0,w2,w3,w1,w34,w6,w15],[237,18,5,2,1,58,11,13,8,60,254,7,3,48,76,78])]
noncomputable def mtop_G7x14:=[([w0,w2,w3,w1,w4,w301,w6],[73,6,7,1,5,237,28,4,3,8,12,10,242,85,76]),([w0,w2,w3,w27,w4,w25,w6],[31,6,237,5,11,14,9,2,10,242,1,8,4,3,73,75]),([w7,w32,w3,w1,w4,w6,w16],[73,7,2,26,54,15,237,16,8,1]),([w7,w32,w3,w1,w4,w9,w6],[75,10,17,3,4,7,237,2,26,1,6,73,81,0]),([w7,w32,w3,w1,w4,w6,w11],[75,26,3,17,7,16,1,4,237,2,15,251,81]),([w0,w12,w2,w3,w18,w6],[75,9,10,4,38,13,74,8,6,15,14,48,239,237,0]),([w0,w2,w3,w1,w4,w305,w6],[78,6,30,75,35,4,10,11,1,32,3,8,12,91,244]),([w0,w2,w3,w1,w4,w322,w6],[237,18,28,31,6,8,5,24,10,9,22,242,80,85]),([w0,w2,w3,w1,w67,w6,w8],[31,237,18,5,8,24,11,19,9,1,264,3,4,64]),([w7,w2,w3,w1,w4,w186,w6],[73,7,2,22,14,15,237,4,5,12,21]),([w7,w2,w3,w1,w4,w189,w6],[3,12,74,7,2,237,4,23,19,17,14,5,245,81]),([w0,w12,w3,w10,w4,w13,w6],[73,6,75,28,9,20,5,8,36,2,15,240,239,250,0]),([w5,w0,w2,w1,w39,w18,w6],[237,34,18,1,6,2,5,9,3,4,11,10,17,74,73,76,243])]
noncomputable def mtop_D7:=(BN (BN (BN (BN (BL mtop_G7x0) (BL mtop_G7x1)) (BN (BL mtop_G7x2) (BL mtop_G7x3))) (BN (BN (BL mtop_G7x4) (BL mtop_G7x5)) (BN (BL mtop_G7x6) (BL mtop_G7x7)))) (BN (BN (BN (BL mtop_G7x8) (BL mtop_G7x9)) (BN (BL mtop_G7x10) (BL mtop_G7x11))) (BN (BL mtop_G7x12) (BN (BL mtop_G7x13) (BL mtop_G7x14)))))
set_option maxHeartbeats 0 in theorem mtop_C7x0 : K false mtop_T mtop_t 6 mtop_D6 mtop_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C7x1 : K false mtop_T mtop_t 6 mtop_D6 mtop_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C7x2 : K false mtop_T mtop_t 6 mtop_D6 mtop_G7x2 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C7x3 : K false mtop_T mtop_t 6 mtop_D6 mtop_G7x3 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C7x4 : K false mtop_T mtop_t 6 mtop_D6 mtop_G7x4 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C7x5 : K false mtop_T mtop_t 6 mtop_D6 mtop_G7x5 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C7x6 : K false mtop_T mtop_t 6 mtop_D6 mtop_G7x6 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C7x7 : K false mtop_T mtop_t 6 mtop_D6 mtop_G7x7 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C7x8 : K false mtop_T mtop_t 6 mtop_D6 mtop_G7x8 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C7x9 : K false mtop_T mtop_t 6 mtop_D6 mtop_G7x9 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C7x10 : K false mtop_T mtop_t 6 mtop_D6 mtop_G7x10 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C7x11 : K false mtop_T mtop_t 6 mtop_D6 mtop_G7x11 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C7x12 : K false mtop_T mtop_t 6 mtop_D6 mtop_G7x12 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C7x13 : K false mtop_T mtop_t 6 mtop_D6 mtop_G7x13 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C7x14 : K false mtop_T mtop_t 6 mtop_D6 mtop_G7x14 = true := rfl
theorem mtop_I7 : LevelNT false mtop_T 7 mtop_D7 := (LN (LN (LN (LN (LL mtop_B mtop_W mtop_I6 mtop_C7x0) (LL mtop_B mtop_W mtop_I6 mtop_C7x1)) (LN (LL mtop_B mtop_W mtop_I6 mtop_C7x2) (LL mtop_B mtop_W mtop_I6 mtop_C7x3))) (LN (LN (LL mtop_B mtop_W mtop_I6 mtop_C7x4) (LL mtop_B mtop_W mtop_I6 mtop_C7x5)) (LN (LL mtop_B mtop_W mtop_I6 mtop_C7x6) (LL mtop_B mtop_W mtop_I6 mtop_C7x7)))) (LN (LN (LN (LL mtop_B mtop_W mtop_I6 mtop_C7x8) (LL mtop_B mtop_W mtop_I6 mtop_C7x9)) (LN (LL mtop_B mtop_W mtop_I6 mtop_C7x10) (LL mtop_B mtop_W mtop_I6 mtop_C7x11))) (LN (LL mtop_B mtop_W mtop_I6 mtop_C7x12) (LN (LL mtop_B mtop_W mtop_I6 mtop_C7x13) (LL mtop_B mtop_W mtop_I6 mtop_C7x14)))))
noncomputable def mtop_G8x0:=[([w0,w12,w2,w3,w10,w4,w6],[54,19,6,7,1,10,14,73,5,3,237,2,15,76,195,101,24,188,80,96,242,0]),([w0,w12,w2,w3,w22,w4,w6],[75,9,10,38,4,13,74,8,6,32,16,14,48,239,80,237,0]),([w0,w81,w2,w3,w1,w4,w6],[83,9,10,23,2,4,3,101,1,19,12,8,6,276,91,0]),([w0,w2,w3,w4,w9,w6,w15,w11],[237,4,26,2,7,1,18,11,13,15,37,240,5,6,88,0]),([w0,w2,w3,w1,w4,w15,w119],[75,88,9,1,3,39,16,15,25,4,12,74]),([w0,w2,w3,w1,w4,w9,w6,w15,w8],[13,7,25,30,29,2,4,1,5,11,3,88,18,240,74,0]),([w5,w0,w32,w3,w1,w4,w6,w8],[73,7,18,4,8,5,25,15,2,29,3,11,21,244,76,271,237,0]),([w0,w7,w2,w3,w1,w4,w6,w119],[75,73,15,4,9,16,2,3,12,83,74]),([w5,w0,w3,w1,w13,w18,w6],[75,17,9,41,4,1,18,28,3,5,6,27,11,22,239,33,77,257]),([w5,w0,w2,w3,w4,w25,w6,w11],[237,34,35,1,6,7,2,15,4,11,5,12,21,238,3,73,105,0]),([w0,w2,w3,w27,w1,w36,w4,w6],[237,31,6,5,11,18,8,1,2,242,14,3,4,10,73,89,76,102,0]),([w0,w2,w3,w4,w25,w6,w15],[88,11,1,6,7,2,4,18,5,28,15,237,29,3,17,31,51,12,34,256,73,253,0])]
noncomputable def mtop_G8x1:=[([w0,w7,w2,w3,w4,w25,w6],[73,6,28,31,15,9,2,5,4,3,12,10,45,237,105,0]),([w5,w0,w2,w3,w4,w40,w25,w6],[237,34,35,1,6,18,2,7,5,4,11,10,17,24,3,139,73,130,243,245,0]),([w5,w0,w2,w1,w287,w19,w4,w6],[255,6,18,1,5,8,56,19,7,239,37,20,36,74,73,95,76]),([w5,w0,w2,w50,w55,w1,w4,w6],[249,29,25,9,3,19,2,18,21,1,4,5,17,45,20,73,241,76,74,151,93,0])]
noncomputable def mtop_G8x2:=[([w0,w7,w2,w3,w1,w4,w16,w8],[73,7,22,4,19,15,244,21,239,2,17,20,5,30,86,0]),([w5,w48,w2,w3,w4,w9,w6,w11],[237,2,43,4,7,15,1,6,13,238,5,8,11,26,37,21,187,105]),([w5,w0,w2,w3,w1,w18,w6,w8],[241,1,18,7,29,4,5,8,25,19,33,2,3,21,20,237,93,254,0]),([w5,w0,w23,w3,w1,w4,w6,w8],[260,11,37,7,20,2,13,1,21,5,8,58,3,79,238,15,4,78,237]),([w5,w0,w106,w3,w1,w4,w6,w8],[253,30,25,29,7,4,2,1,8,15,3,19,5,238,20,78,79,237]),([w0,w12,w2,w3,w1,w4,w98,w6],[76,6,3,9,4,242,23,10,24,81,74,230,149,252,0]),([w0,w12,w2,w3,w1,w4,w6,w24],[76,24,3,9,23,4,81,14,74,42,16,6,239,221,252,0]),([w0,w12,w2,w3,w1,w4,w26,w6],[73,6,7,1,5,248,56,28,2,13,8,3,10,80,242,0]),([w0,w12,w2,w3,w1,w4,w6,w16],[237,19,7,2,23,6,1,24,8,239,5,14,4,63,112,81,76,0]),([w0,w12,w2,w3,w1,w4,w9,w6],[75,6,9,3,4,2,237,10,74,8,24,76,100,81,0]),([w0,w12,w2,w3,w1,w4,w6,w11],[75,3,12,9,4,2,21,237,23,74,8,6,16,97,81,73]),([w0,w7,w2,w3,w4,w9,w6,w11],[237,13,43,23,6,7,2,1,4,238,37,26,5,21,73,0]),([w5,w0,w3,w1,w13,w9,w6,w8],[257,1,29,9,4,25,8,18,5,20,3,21,75,49,77,73,238,249,0]),([w5,w0,w2,w3,w4,w9,w6,w47],[237,1,6,7,2,53,43,15,30,3,5,24,11,21,17,73,4,26,37,238]),([w5,w0,w2,w3,w4,w59,w6,w11],[237,34,1,7,2,35,15,6,11,22,24,5,21,17,73,13,37,33,238]),([w5,w0,w23,w3,w4,w9,w6,w11],[237,1,6,13,2,43,15,7,4,238,25,5,8,59,37,26,21,0]),([w5,w0,w2,w3,w25,w6,w8],[31,1,8,32,14,73,7,29,25,2,237,21,5,45,77,173,3,4,11,12,241,0])]
noncomputable def mtop_G8x3:=[([w7,w2,w3,w1,w29,w4,w6,w16],[73,2,7,54,12,23,237,4,14,5,6,16,112,75,0]),([w7,w2,w3,w1,w29,w4,w9,w6],[83,73,6,3,2,5,4,9,237,10,74,100,0]),([w7,w2,w3,w1,w29,w4,w6,w11],[83,3,12,2,9,4,21,237,23,16,74,97,82,73,0]),([w0,w7,w2,w1,w19,w4,w6],[75,9,10,2,4,38,3,16,74,6,14,22,33,239,83,237,0]),([w5,w0,w2,w1,w177,w4,w6],[75,9,10,2,12,4,1,44,6,16,13,249,74,30,33,76]),([w5,w2,w3,w1,w45,w4,w6,w16],[73,7,22,8,14,6,237,4,5,1,12,16,78,75]),([w5,w2,w3,w1,w45,w4,w9,w6],[73,6,79,17,9,3,4,1,10,237,74,76]),([w5,w0,w2,w50,w1,w9,w6,w8],[241,1,29,9,4,5,25,18,17,16,35,21,24,30,31,3,264,93,238,0]),([w5,w2,w3,w1,w45,w4,w6,w11],[79,3,12,1,2,9,4,237,23,76,16,39,74,73]),([w5,w0,w3,w1,w75,w19,w4,w6],[75,17,9,6,16,1,14,18,22,160,74,239,2,33]),([w5,w0,w3,w1,w75,w4,w18,w6],[75,10,9,17,4,18,3,1,239,33,74,2,241]),([w5,w0,w2,w1,w19,w18,w6],[75,9,10,2,4,1,18,3,16,6,14,74,22,33,239,241,76]),([w0,w2,w1,w19,w4,w6,w15],[75,9,29,17,4,1,3,18,12,6,16,254,74,2,22,48]),([w5,w0,w2,w3,w1,w4,w318,w6],[73,75,9,3,10,4,33,1,17,30,74,241,102]),([w5,w0,w44,w2,w1,w4,w39,w6],[245,6,52,26,1,2,4,237,11,17,46,32,25,24,10,74])]
noncomputable def mtop_G8x4:=[([w0,w2,w1,w10,w4,w6,w15,w16],[237,14,11,5,22,4,2,1,24,9,256,6,44,60,16,74,0]),([w2,w3,w1,w46,w4,w6],[6,3,7,38,14,80,10,76,5,16,17,78,4,54,12,23,85,73,90,0]),([w5,w2,w3,w1,w45,w18,w6],[79,10,2,18,4,14,1,3,9,6,16,76,74,22,239,33,241]),([w7,w2,w3,w1,w175,w4,w6],[75,9,2,12,23,4,3,19,1,73,22,6,30,50,238,83,0]),([w7,w2,w3,w1,w4,w20,w6,w16],[73,7,2,32,28,55,22,4,239,5,19,8,47,30,237,82,0]),([w7,w2,w3,w1,w4,w20,w9,w6],[73,6,7,3,5,2,4,30,10,75,239,77,82,237,238,74,0]),([w7,w2,w3,w1,w4,w20,w6,w11],[74,7,3,43,2,21,238,32,4,28,17,5,23,75,82,247,0]),([w0,w7,w2,w1,w10,w4,w6,w16],[237,19,4,54,6,5,2,24,9,239,1,75,14,40,0]),([w5,w0,w2,w3,w1,w181,w4,w6],[74,3,12,7,21,237,2,23,16,17,14,5,6,86,246,91,85,0]),([w5,w0,w2,w3,w1,w180,w4,w6],[73,75,9,23,4,12,17,16,22,78,0]),([w5,w0,w2,w3,w1,w20,w9,w6,w8],[4,29,7,8,19,30,5,21,2,3,73,75,133,0]),([w5,w0,w2,w170,w1,w4,w6,w16],[78,12,17,4,15,7,25,239,5,16,1,14,6,24,92,76]),([w5,w0,w2,w1,w52,w4,w6,w16],[237,34,18,1,2,9,5,35,11,53,60,33,24,249,4,19,47,92,0]),([w5,w0,w2,w1,w19,w4,w6,w16],[237,34,18,8,1,7,5,6,19,239,22,25,2,4,40,24]),([w5,w0,w3,w1,w52,w139,w4,w6],[237,34,35,18,1,2,29,7,19,5,11,241,13,3,40,39,75,160,0]),([w5,w0,w2,w1,w19,w4,w26,w6],[248,18,8,1,6,5,28,7,10,2,13,239,73,74]),([w5,w0,w2,w1,w19,w4,w9,w6],[75,10,9,4,1,13,2,237,18,74,76,6,24,79,77]),([w5,w0,w2,w1,w19,w4,w6,w11],[75,3,12,1,9,2,4,237,16,74,192,25,39,79,239]),([w5,w0,w2,w1,w19,w4,w117,w6],[248,18,8,1,6,5,7,56,10,28,2,239,13,3,74])]
noncomputable def mtop_G8x5:=[([w5,w0,w3,w1,w20,w13,w9,w6],[75,73,6,17,13,9,4,49,3,74,26,28,238,0]),([w5,w0,w53,w2,w1,w4,w39,w6],[245,47,34,32,1,6,11,17,46,237,24,2,3,21,78,154,0]),([w5,w0,w2,w22,w1,w4,w39,w6],[237,34,4,1,2,9,18,6,10,5,11,3,17,24,154,74,73,170,76,243,245,0]),([w5,w0,w2,w50,w1,w4,w6,w33],[252,5,10,11,32,17,20,31,1,42,2,4,30,35,9,3,78,73,86,240]),([w12,w2,w3,w14,w1,w4,w6],[74,7,42,14,8,4,16,31,32,10,101,2,5,237,23,1,12,171,246,0]),([w5,w0,w44,w2,w10,w4,w6,w16],[78,26,32,17,25,40,237,1,2,24,260,11,62,22,16,76]),([w0,w2,w3,w1,w83,w19,w4,w6],[75,9,2,16,36,22,14,6,18,74,239,1,237]),([w0,w2,w3,w1,w83,w4,w18,w6],[75,10,9,4,3,18,1,2,239,33,74,76,241]),([w5,w0,w1,w75,w19,w4,w6],[75,17,9,10,4,1,18,3,6,16,14,74,2,22,33,239,241]),([w5,w0,w2,w137,w1,w4,w26,w6],[78,21,22,1,8,3,7,12,248,2,15,14,46,92,244]),([w0,w2,w3,w27,w1,w4,w142,w6],[75,6,9,3,4,18,10,74,241,25,24,76,79,103,265,237,0]),([w5,w0,w2,w3,w1,w4,w184,w6],[73,7,23,4,28,78,25,5,22,21,239,8,30,238,0]),([w5,w0,w2,w3,w1,w4,w185,w6],[74,3,14,7,17,23,21,5,238,4,247,12,87,0])]
noncomputable def mtop_G8x6:=[([w0,w2,w3,w1,w4,w15,w16,w8],[88,27,7,22,19,6,1,5,18,4,2,58,256,20,11,15,47,55,73,0]),([w0,w2,w3,w1,w4,w15,w11,w8],[240,7,27,39,32,58,3,11,20,8,5,42,48,1,31,29,79,76,111,237,0]),([w5,w0,w2,w1,w19,w36,w4,w6],[237,18,1,2,7,35,6,34,5,11,24,10,17,74,73,76,243,0]),([w5,w0,w3,w82,w1,w4,w13,w6],[73,23,8,4,9,50,3,246,25,107,20,26,45,75,0]),([w0,w2,w1,w83,w19,w4,w6],[76,9,74,25,10,3,4,18,33,16,14,1,2,22,6,239,241]),([w0,w2,w3,w1,w4,w77,w6,w15],[79,29,17,18,253,1,13,7,20,55,15,3,78,75,85]),([w0,w2,w3,w1,w52,w4,w6,w15],[237,18,5,11,14,2,13,1,16,7,8,254,3,60,48,75,78,0]),([w0,w2,w3,w1,w19,w4,w6,w15],[75,9,29,17,12,22,16,6,74,18,255,1,2,248]),([w0,w2,w3,w1,w4,w18,w6,w15],[75,9,29,17,4,3,18,1,254,74,2,6]),([w7,w3,w14,w1,w4,w13,w6],[136,131,6,15,168,20,26,22,9,17,4,1,42,74,243,238,0]),([w0,w7,w2,w3,w1,w4,w9,w6,w8],[13,7,10,2,1,5,4,21,73,83,3,244,77,0]),([w0,w2,w3,w27,w1,w4,w26,w6],[248,7,10,27,18,8,56,6,5,11,14,242,1,3,73,78]),([w0,w2,w3,w27,w1,w4,w6,w16],[239,5,27,8,44,40,7,14,24,6,11,1,16,78,47,240,135,0]),([w0,w2,w3,w27,w1,w4,w9,w6],[75,6,9,3,4,25,10,237,2,74,8,24,76,79,0]),([w0,w2,w3,w27,w1,w4,w6,w11],[75,3,12,9,25,4,237,2,16,74,8,6,39,76,79,242,0]),([w5,w0,w3,w1,w4,w62,w6],[6,3,1,8,23,7,20,259,28,27,21,150,4,238,2,12,33,11,57,74,245,85,0])]
noncomputable def mtop_G8x7:=[([w5,w0,w2,w3,w9,w6,w11,w8],[237,1,35,33,5,24,17,18,7,4,25,2,15,37,238,77,0]),([w0,w2,w3,w1,w4,w6,w15,w192],[79,240,13,1,18,14,5,4,7,15,16,25,3,85,78]),([w0,w2,w3,w1,w4,w6,w15,w119],[75,88,9,1,4,15,16,18,2,3,74]),([w0,w3,w1,w4,w13,w6,w15,w16],[256,27,22,7,60,20,15,28,5,1,17,18,253,4,51,88]),([w0,w3,w1,w4,w13,w9,w6,w15],[75,29,4,11,3,9,17,1,88,74,6,18,51,240,254,242,0]),([w0,w3,w1,w4,w13,w6,w15,w11],[75,3,26,27,9,240,1,20,28,6,17,51,74,99,0]),([w5,w3,w1,w45,w75,w4,w6],[79,17,10,18,4,1,3,14,16,6,76,74,22,239,33,9,241,80]),([w5,w0,w3,w1,w4,w66,w6],[73,6,8,3,49,5,4,9,26,15,41,82,2,251,107,75,244,0]),([w5,w0,w3,w1,w18,w191,w6],[75,17,41,9,4,1,18,28,3,5,20,6,27,11,22,239,33,257]),([w5,w0,w3,w1,w4,w90,w6],[6,1,13,8,49,78,5,20,11,7,15,246,4,26,2,3,41,143,27,238,82,245,79,0])]
noncomputable def mtop_G8x8:=[([w0,w49,w3,w1,w4,w6],[13,19,6,23,8,1,73,22,12,75,5,4,3,49,41,207,85,81,0]),([w0,w7,w2,w3,w55,w1,w4,w6,w8],[13,38,19,21,5,1,2,7,17,10,3,20,4,73,75,270,0]),([w0,w12,w2,w3,w1,w36,w4,w6],[73,6,1,7,5,237,13,28,2,8,3,4,12,10,242,80,76,0]),([w0,w7,w3,w1,w4,w13,w6,w16],[73,22,7,28,6,4,15,267,5,26,20,83,239,0]),([w0,w7,w3,w1,w4,w13,w9,w6],[75,6,73,13,9,4,83,1,3,74,41,238,243,0]),([w0,w7,w3,w1,w4,w13,w6,w11],[75,3,26,9,1,238,23,20,6,13,28,83,0]),([w5,w0,w3,w10,w4,w13,w6,w11],[259,39,1,22,20,7,28,2,15,6,27,3,238,8,5,33,73,0]),([w5,w0,w3,w1,w4,w13,w6,w47],[245,6,1,4,8,5,28,3,22,20,15,25,238,2,9,26,76,82,77,0]),([w5,w0,w2,w3,w1,w293,w4,w6],[79,21,17,1,7,14,16,237,32,27,3,2,78,46,6,12,91,77,84,246]),([w5,w0,w3,w1,w4,w90,w6,w11],[251,3,6,1,20,5,8,26,238,11,9,15,2,13,33,143,82,94]),([w5,w0,w23,w3,w1,w140,w4,w6],[245,6,3,1,7,8,15,4,2,26,21,238,25,28,5,33,78,94,0]),([w7,w2,w3,w14,w1,w4,w6,w8],[244,22,7,2,10,15,20,4,1,5,21,17,13,19,30,278,86,74,263,237,0]),([w5,w0,w2,w3,w1,w4,w6,w331],[75,9,3,1,23,16,12,2,4,238,76,74]),([w5,w0,w2,w3,w109,w10,w4,w6],[78,6,12,7,1,237,3,32,50,17,2,27,14,46,79,73,86,246]),([w0,w2,w3,w1,w52,w178,w4,w6],[237,18,1,7,29,2,14,11,13,5,8,16,241,3,40,39,75,78,0]),([w5,w0,w3,w1,w4,w40,w143,w6],[237,34,35,18,1,6,2,7,5,4,11,10,75,17,3,24,130,243,0]),([w5,w0,w32,w3,w1,w10,w4,w6],[73,75,7,26,6,17,5,16,36,67,237,74,0]),([w5,w48,w3,w1,w4,w13,w6,w11],[75,3,26,17,4,1,9,238,15,11,5,20,83,0]),([w5,w0,w132,w3,w1,w10,w4,w6],[73,79,7,14,6,17,5,16,36,22,237,12,74,0]),([w5,w48,w2,w3,w1,w140,w4,w6],[245,6,3,1,7,8,15,4,2,11,21,238,14,5,12,45,75,105])]
noncomputable def mtop_G8x9:=[([w7,w2,w14,w1,w10,w4,w6],[74,31,14,3,6,1,10,2,9,16,237,5,4,22,12,263,77,0]),([w5,w0,w2,w3,w1,w4,w114,w6],[73,30,7,4,25,5,8,42,2,19,3,15,10,31,246,86,237,240,0]),([w5,w0,w2,w3,w1,w4,w190,w6],[73,75,9,4,23,19,17,3,30,0]),([w5,w0,w3,w1,w4,w89,w13,w6],[73,23,8,6,9,3,4,25,245,21,107,26,45,75,238,0])]
noncomputable def mtop_G8x10:=[([w0,w7,w2,w3,w1,w52,w4,w6],[237,19,13,38,7,40,2,39,1,75,17,5,14,3,269,80,86,250,255,0]),([w0,w7,w2,w3,w1,w19,w4,w6],[75,9,2,16,36,22,14,6,74,38,239,237,0]),([w0,w7,w2,w3,w1,w4,w18,w6],[75,9,10,4,38,3,2,239,1,33,74,83,73,0]),([w0,w2,w3,w1,w86,w4,w6],[34,135,6,11,5,22,10,7,75,1,78,13,12,2,256,3,16,18,80,96,237,77,241,0]),([w5,w0,w2,w3,w1,w289,w4,w6],[73,75,9,12,6,1,16,3,42,74,238,78]),([w5,w0,w2,w3,w1,w290,w4,w6],[73,39,1,7,28,237,40,74,17,3,12,78,84]),([w5,w0,w2,w3,w1,w177,w4,w6],[73,75,9,12,6,1,16,22,36,74,237,76]),([w5,w0,w3,w1,w4,w13,w6,w33],[246,6,1,13,9,20,2,15,11,49,5,4,8,3,26,41,82,76,77,240]),([w5,w0,w3,w1,w4,w62,w6,w11],[3,12,277,6,1,8,238,20,15,9,2,13,25,28,150,74,0]),([w5,w0,w2,w3,w1,w10,w18,w6],[75,9,36,16,2,14,6,1,239,44,74,3,237,76,79,77]),([w5,w0,w23,w3,w1,w10,w4,w6],[79,17,20,6,27,7,12,50,1,237,78,145,3,74,246,238]),([w5,w0,w2,w3,w1,w4,w34,w6],[249,18,29,27,7,2,1,13,8,21,5,11,137,45,40,93,237,266,84,0]),([w5,w0,w2,w3,w1,w52,w34,w6],[237,35,18,1,2,19,7,29,5,11,137,13,14,40,39,93,250,0]),([w5,w0,w2,w3,w1,w10,w34,w6],[237,29,7,1,2,16,11,5,3,137,40,8,27,21,241,77,76]),([w5,w0,w94,w3,w1,w10,w4,w6],[79,17,14,27,7,6,16,50,1,5,237,44,78,3,12,81,246,238]),([w5,w0,w2,w3,w1,w19,w18,w6],[75,9,2,93,1,18,14,6,74,16,22,239,33]),([w5,w0,w2,w3,w1,w291,w4,w6],[75,9,36,16,2,22,6,14,18,1,239,74,3,33,76,93])]
noncomputable def mtop_G8x11:=[([w5,w0,w3,w1,w4,w13,w40,w6],[243,6,4,1,8,18,5,3,28,9,41,249,25,2,75,22,73,0])]
noncomputable def mtop_G8x12:=[([w7,w2,w3,w1,w29,w10,w4,w6],[83,73,6,12,2,5,16,9,36,237,74,108,0]),([w5,w0,w1,w19,w4,w13,w6],[75,17,41,9,1,18,13,28,6,20,5,22,27,11,33,239,77,257]),([w5,w2,w3,w1,w45,w10,w4,w6],[73,6,76,1,9,12,78,36,16,237,74]),([w5,w0,w2,w1,w26,w16,w8],[8,7,22,6,1,77,31,5,163,11,248,4,15,25,73,2,20,14,3,244,239,0]),([w5,w2,w3,w1,w45,w19,w4,w6],[79,2,14,36,22,16,6,18,239,1,9,74,76,237]),([w5,w2,w3,w1,w45,w4,w18,w6],[79,10,4,18,3,76,33,239,1,9,2,74,241]),([w0,w2,w3,w1,w10,w4,w6,w15,w8],[27,7,2,29,1,19,5,3,8,44,20,237,256,78,240,241,275]),([w7,w2,w3,w1,w10,w112,w4,w6],[73,6,14,237,2,7,5,16,50,12,74,108,0]),([w2,w3,w27,w1,w46,w4,w6],[79,10,24,3,4,9,11,6,76,74,44,16,14,242,18,80,239,241,0]),([w0,w2,w27,w1,w76,w4,w6],[79,10,9,24,4,25,6,3,74,16,76,44,18,239,241,118,0]),([w5,w0,w2,w1,w19,w10,w4,w6],[75,9,12,2,6,16,1,36,239,44,74,237,76,79]),([w5,w2,w3,w1,w52,w111,w4,w6],[237,34,35,18,2,29,7,1,19,5,39,241,13,3,40,74,73,0]),([w5,w0,w2,w1,w52,w19,w4,w6],[237,34,18,1,2,7,29,35,19,5,11,241,13,95,39,74,76,0]),([w5,w2,w3,w1,w10,w111,w4,w6],[73,39,17,1,7,5,14,78,237,40,12,74]),([w5,w0,w2,w1,w19,w4,w18,w6],[75,10,9,4,18,3,1,2,239,33,74,76,241])]
noncomputable def mtop_G8x13:=[([w0,w12,w2,w58,w1,w4,w6],[76,42,81,24,16,9,3,4,74,23,242,10,158,96,239,0]),([w7,w2,w3,w14,w1,w4,w9,w6],[74,7,10,2,237,1,4,26,13,42,136,5,38,0]),([w7,w2,w3,w14,w1,w4,w6,w11],[74,7,12,2,238,1,4,42,14,23,247,5,16,13,82,86,0]),([w0,w7,w3,w1,w10,w4,w13,w6],[75,73,6,28,20,9,5,36,83,1,26,239,238,250,0]),([w0,w3,w27,w1,w4,w13,w6],[75,9,41,27,28,4,3,6,1,8,20,2,18,11,44,242,74,99,239,257,0]),([w5,w0,w3,w1,w174,w4,w6],[75,73,17,15,19,13,4,5,3,12,87,85,0]),([w5,w0,w3,w1,w52,w4,w13,w6],[250,29,11,18,8,13,9,20,1,2,5,39,249,75,3,40,73,0]),([w5,w0,w3,w1,w19,w4,w13,w6],[75,17,9,28,27,20,36,22,6,18,1,5,239,33,250]),([w5,w0,w3,w1,w4,w18,w191,w6],[75,41,17,4,18,3,11,9,1,239,5,33,257]),([w0,w7,w3,w1,w4,w13,w6,w8],[73,49,13,21,9,5,15,20,244,3,4,2,83,41,0]),([w5,w0,w2,w137,w1,w10,w4,w6],[79,17,46,1,14,16,44,47,237,50,78,2,9,12,92,246]),([w0,w7,w2,w1,w4,w39,w6],[73,6,28,32,4,9,2,5,12,3,10,237,146,45,75,0]),([w0,w2,w1,w4,w26,w6,w15,w16],[240,7,22,25,31,55,2,11,15,14,1,12,88,5,47,18,237,239,0]),([w5,w0,w14,w1,w10,w4,w13,w6],[75,73,9,28,17,6,5,41,3,20,22,26,13,258,0]),([w5,w0,w2,w1,w4,w37,w6],[6,28,1,18,8,5,13,237,7,24,10,141,11,22,249,2,27,37,77,33,84,239,0]),([w5,w0,w2,w1,w39,w6,w8],[31,1,8,32,14,73,7,29,25,2,237,21,5,45,202,77,3,16,11,12,249,0])]
noncomputable def mtop_G8x14:=[([w5,w0,w2,w3,w1,w109,w4,w6,w8],[3,1,7,2,20,61,32,58,8,25,4,19,76,238,133,78,237]),([w0,w73,w2,w3,w1,w4,w6],[83,9,10,23,13,2,19,4,12,1,73,8,6,3,30,91,237,244,0]),([w0,w74,w2,w3,w1,w4,w6],[83,9,23,19,13,6,1,8,12,2,4,21,238,3,155,0]),([w0,w2,w3,w1,w4,w6,w15,w99],[247,31,14,18,2,6,1,7,19,88,5,25,3,4]),([w0,w2,w3,w1,w4,w6,w15,w33],[237,31,19,8,18,1,6,5,2,11,240,20,3,79,78,91]),([w5,w2,w3,w1,w4,w9,w115,w6],[73,6,17,1,7,5,31,237,74,26,3,4,10]),([w5,w2,w3,w1,w4,w183,w6,w11],[74,3,12,7,2,238,21,15,14,4,247,1,5,25,80,78,126])]
noncomputable def mtop_G8x15:=[([w7,w2,w3,w1,w10,w4,w20,w6],[73,6,7,28,5,1,2,19,36,74,22,43,239,75,113,77,238,269,237,0]),([w0,w3,w1,w4,w13,w6,w15,w8],[49,240,27,9,3,29,15,4,1,5,253,20,11,18,51,77,75,203,257,0]),([w5,w0,w2,w3,w1,w36,w77,w6],[237,1,34,35,6,7,2,15,10,4,17,25,51,78,20,3,12,73,243,0]),([w5,w0,w53,w2,w3,w4,w25,w6],[245,47,34,32,8,1,6,11,13,237,24,2,46,3,21,139,0]),([w5,w0,w2,w3,w1,w40,w18,w6],[237,35,18,1,2,7,6,34,5,4,11,10,17,74,3,24,76,243,0]),([w5,w0,w2,w3,w1,w36,w18,w6],[237,35,18,1,6,2,7,34,5,4,11,10,17,74,3,73,76,243,0]),([w5,w0,w23,w3,w1,w36,w4,w6],[237,35,1,6,7,2,15,26,11,4,5,24,21,17,78,3,94,243,0]),([w5,w0,w252,w2,w3,w4,w25,w6],[245,6,52,26,1,8,4,2,11,46,32,237,25,24,10]),([w0,w12,w2,w3,w4,w9,w6],[6,13,38,7,1,43,73,5,4,76,15,237,8,10,2,26,24,196,242,149,80,0]),([w0,w7,w2,w3,w1,w18,w6],[75,9,10,2,4,38,3,14,74,6,16,22,239,33,83,237,0]),([w0,w2,w3,w1,w4,w40,w6,w15],[237,18,28,4,2,5,1,11,3,7,29,254,6,75,80,88,0]),([w0,w2,w3,w1,w4,w67,w9,w6],[6,237,13,7,1,18,5,8,11,4,2,26,10,242,3,0]),([w0,w2,w3,w1,w4,w25,w6,w15],[237,28,4,2,7,29,1,11,3,256,6,5,12,102,0]),([w5,w0,w23,w3,w10,w4,w6],[78,1,8,6,7,20,14,5,15,37,27,50,3,238,237,145,0]),([w5,w0,w2,w3,w1,w34,w6],[29,31,1,18,8,7,137,14,11,237,5,21,93,2,37,40,33,241,77,80,266,0])]
noncomputable def mtop_G8x16:=[([w0,w7,w2,w3,w1,w10,w4,w6,w8],[7,1,2,10,19,21,5,8,73,237,20,263,239,276,0]),([w0,w7,w2,w3,w22,w1,w4,w6,w8],[13,38,19,7,1,2,10,5,39,20,3,4,73,83,291,255,0]),([w0,w2,w3,w27,w1,w4,w6,w8],[241,27,7,10,4,5,18,1,19,8,3,2,39,20,240,237,73,135,111,0]),([w5,w0,w2,w3,w172,w1,w4,w6,w8],[1,7,8,29,4,30,2,19,5,3,39,73,51,20,75,241,147,178,249]),([w0,w2,w3,w1,w4,w40,w187,w6],[237,18,1,28,7,2,4,35,6,5,24,10,11,75,3,8,89,139,243,0]),([w5,w2,w3,w1,w4,w40,w115,w6],[237,34,35,18,2,6,5,1,7,4,11,10,74,17,3,24,73,243,0]),([w0,w12,w2,w3,w58,w1,w4,w6],[76,42,24,9,242,23,16,74,81,6,14,96,239,158,0]),([w0,w12,w2,w3,w1,w10,w4,w6],[75,9,10,6,12,16,2,237,74,8,3,76,108,81,101,73,0]),([w0,w81,w2,w3,w1,w10,w4,w6],[83,9,6,19,12,1,2,36,237,5,242,54,8,108,101,0]),([w7,w2,w3,w1,w4,w9,w116,w6],[73,6,3,237,2,7,5,4,26,10,100,0]),([w5,w0,w2,w14,w1,w10,w4,w6,w8],[8,5,29,9,19,21,73,2,237,263,20,86,133,74,0]),([w5,w0,w44,w2,w3,w4,w25,w6],[245,6,52,26,1,68,8,4,11,237,2,25,46,24,10,76]),([w5,w0,w2,w3,w1,w110,w4,w6],[249,27,29,7,18,2,19,3,21,1,5,8,93,45,20,40,241,80,84,0]),([w5,w0,w2,w3,w1,w26,w18,w6],[248,18,8,1,6,5,7,14,2,239,13,73,3,36,74])]
noncomputable def mtop_G8x17:=[([w7,w32,w3,w1,w4,w6],[26,6,3,7,80,15,10,82,17,16,54,4,73,1,38,74,0]),([w0,w2,w3,w1,w4,w113,w6,w15],[78,29,75,13,30,11,1,32,4,26,253,3,18,74,85,0]),([w0,w2,w3,w1,w4,w6,w15,w118],[78,12,75,32,4,16,3,11,1,59,254,85,74]),([w0,w2,w3,w10,w4,w9,w6,w15],[237,7,29,27,2,18,1,26,44,24,11,5,6,8,88,51,74]),([w0,w2,w3,w10,w4,w6,w15,w11],[237,7,27,22,16,14,15,2,1,240,11,5,3,6,48,44,78,121,0]),([w0,w2,w3,w1,w4,w59,w6,w15],[237,28,7,2,29,27,18,1,24,35,6,5,256,22,0]),([w0,w2,w3,w1,w4,w6,w15,w47],[237,19,3,7,27,15,60,2,4,14,240,1,12,44,79,88,91]),([w0,w23,w3,w1,w4,w6,w15,w11],[79,3,12,27,240,7,1,19,2,20,6,74,142,0]),([w48,w2,w3,w1,w4,w6,w15,w11],[75,3,12,9,240,27,1,19,15,4,2,79,97,0]),([w5,w0,w2,w1,w26,w6,w16,w8],[248,1,7,2,15,20,22,25,5,8,77,163,11,0])]
noncomputable def mtop_G8x18:=[([w0,w2,w3,w27,w1,w10,w4,w6],[75,9,6,16,12,25,36,237,2,74,8,242,76,79,0]),([w0,w2,w3,w1,w86,w10,w4,w6],[237,7,27,14,2,6,5,16,44,1,242,36,11,8,12,0]),([w0,w2,w3,w27,w1,w76,w4,w6],[75,9,6,24,44,36,16,74,239,266,25,14,76,79,0]),([w0,w2,w1,w4,w39,w6,w15],[88,32,11,55,1,4,9,2,18,28,237,5,3,29,6,17,51,12,34,256,75,73,253,0]),([w7,w3,w1,w29,w4,w13,w6],[75,73,17,23,4,26,9,20,3,99,0]),([w5,w3,w1,w45,w4,w13,w6],[75,73,17,4,9,23,1,3,20,26,28]),([w5,w0,w2,w1,w4,w9,w37,w6],[237,6,1,13,2,9,18,5,24,43,11,10,4,141,26,74,76,77,243]),([w5,w0,w3,w1,w75,w18,w6],[75,17,9,10,4,1,18,3,16,14,6,74,2,22,239,33,241]),([w5,w0,w2,w1,w4,w39,w6,w11],[237,34,3,1,6,2,9,15,11,4,5,12,21,238,74,73,146,76,0]),([w0,w3,w1,w10,w4,w13,w6,w15],[75,29,27,28,9,20,6,17,1,5,256,3,26,44,51,240,254,0]),([w5,w0,w3,w1,w20,w13,w6,w8],[73,2,15,9,3,21,45,4,5,244,8,29,75,238,0]),([w5,w2,w1,w45,w19,w4,w6],[75,9,10,2,4,18,1,3,16,6,14,74,22,33,239,241,76])]
noncomputable def mtop_G8x19:=[([w7,w2,w3,w1,w4,w20,w6,w8],[73,32,4,7,2,5,30,17,3,21,244,1,10,74,87,238,0]),([w0,w7,w2,w50,w1,w4,w6,w8],[73,30,31,9,5,19,21,244,15,3,4,2,17,20,10,86,0]),([w5,w0,w2,w1,w10,w4,w16,w8],[239,5,1,3,55,8,44,47,11,2,40,20,10,241,6,92,0]),([w0,w2,w3,w1,w83,w18,w6],[75,9,10,2,4,1,3,18,14,6,16,74,22,239,33,241,76]),([w5,w0,w2,w1,w19,w4,w6,w8],[241,1,18,7,29,2,19,5,13,25,33,8,50,20,77,237,95,254,0]),([w12,w2,w3,w1,w4,w20,w6],[74,7,6,28,10,4,8,2,32,3,19,73,75,5,1,43,81,80,239,0]),([w5,w0,w2,w1,w10,w4,w6,w16,w8],[1,44,8,4,9,5,25,2,19,77,20,237,249,256,258]),([w0,w3,w1,w83,w75,w4,w6],[75,9,10,4,1,3,18,2,16,14,6,74,22,239,33,241,76]),([w7,w2,w3,w82,w1,w4,w6],[31,19,23,7,2,42,1,246,4,22,5,14,80,12,238,17,46,3,63,30,21,237,82,74,0]),([w0,w2,w50,w1,w4,w6,w15,w8],[30,240,9,25,31,29,20,11,15,2,17,5,3,4,1,58,18,275,241,0]),([w7,w2,w3,w1,w29,w4,w6,w8],[73,31,38,2,5,7,20,23,50,17,3,4,21,10,19,75,237,238,111,244,0]),([w0,w7,w2,w1,w4,w26,w6,w16],[73,7,22,28,4,6,248,2,15,13,5,12,0]),([w5,w0,w1,w10,w4,w13,w6,w16],[285,5,6,17,44,1,4,9,28,40,25,20,2,286,26,75,77,256,258,249]),([w5,w0,w2,w10,w4,w9,w6,w16],[237,4,2,9,1,44,43,6,5,24,77,30,25,8,26,74,0]),([w5,w0,w2,w10,w4,w6,w16,w11],[237,34,33,11,5,8,44,1,9,24,2,15,6,258,19,22,92,0]),([w5,w0,w2,w1,w4,w59,w6,w16],[237,34,1,18,2,9,4,6,35,5,77,28,3,40,0]),([w5,w0,w2,w1,w4,w40,w37,w6],[237,34,18,1,2,7,6,10,4,5,8,11,3,239,0]),([w5,w2,w3,w1,w45,w4,w6,w8],[73,30,7,4,5,25,8,39,2,3,1,29,23,11,20,31,237,76,240])]
noncomputable def mtop_G8x20:=[([w12,w2,w3,w1,w29,w4,w6],[75,9,6,3,16,12,2,8,4,23,10,74,242,237,0]),([w0,w12,w2,w3,w1,w4,w6,w8],[31,7,1,23,8,10,19,5,2,21,4,133,20,3,248,76,32,204,101,240,252,239,0]),([w0,w7,w2,w3,w1,w26,w6,w8],[73,7,19,15,22,13,248,2,5,17,21,86,0]),([w0,w7,w2,w3,w1,w9,w6,w8],[237,13,19,38,7,2,5,24,10,1,21,17,147,3,4,75,0]),([w5,w0,w2,w14,w10,w4,w9,w6],[73,8,6,9,237,13,26,5,30,3,10,74,86,77,0]),([w5,w0,w2,w14,w10,w4,w6,w11],[74,14,15,9,237,2,16,8,13,3,6,258,5,73,86,78,0]),([w5,w0,w2,w3,w1,w113,w6,w8],[244,32,29,25,8,16,31,1,30,2,21,3,4,253,11,76,77,78]),([w5,w0,w3,w4,w13,w9,w6,w11],[251,4,6,1,49,8,5,13,33,238,11,2,15,9,21,73,0]),([w5,w0,w2,w3,w10,w9,w6,w8],[237,1,18,2,7,16,29,27,5,8,3,22,241,21,77,0]),([w5,w48,w2,w3,w10,w4,w6,w11],[237,19,2,7,15,3,6,1,14,238,27,5,8,39,228,113,86]),([w5,w0,w2,w3,w1,w59,w6,w8],[237,1,34,18,2,7,29,5,35,25,16,17,13,3,77,21,93,241,0]),([w5,w162,w2,w3,w1,w4,w6,w47],[237,34,53,2,7,15,1,6,19,3,5,11,238,4,12,81,0]),([w5,w0,w2,w3,w1,w9,w16,w8],[237,6,1,7,2,18,16,29,5,53,25,77,17,4,21,239,0]),([w5,w48,w23,w3,w1,w4,w6,w11],[79,3,12,17,238,1,4,11,5,7,20,15,81]),([w5,w48,w2,w3,w1,w4,w6,w47],[237,34,53,2,7,15,1,6,19,3,5,11,238,4,12,81,0])]
noncomputable def mtop_G8x21:=[([w0,w2,w3,w1,w4,w6,w24],[13,19,23,7,6,1,8,237,14,5,4,2,240,3,12,48,155,76,42,110,81,0]),([w0,w7,w2,w3,w10,w4,w9,w6],[73,6,237,43,7,1,2,5,10,8,26,24,3,0]),([w0,w7,w2,w3,w10,w4,w6,w11],[237,19,23,7,3,6,2,1,14,238,8,5,39,86,113,0]),([w0,w7,w2,w3,w1,w4,w59,w6],[73,6,237,28,13,7,5,1,2,24,10,3,81,0]),([w0,w7,w2,w3,w1,w4,w6,w47],[237,19,4,23,6,7,2,3,1,238,81,14,5,12,73]),([w0,w7,w23,w3,w1,w4,w6,w11],[238,7,3,19,6,23,1,2,12,247,13,20,81,74]),([w0,w2,w3,w27,w4,w6,w11],[13,7,27,14,23,6,75,59,16,240,5,8,4,11,1,44,2,39,24,265,74,176,266,0]),([w5,w0,w2,w3,w1,w4,w311,w6],[73,6,76,9,1,3,4,74,238,17,12,10]),([w5,w0,w2,w3,w1,w4,w6,w328],[76,86,12,23,9,1,4,2,238,74,3,16]),([w5,w0,w2,w3,w1,w288,w4,w6],[73,6,1,7,28,78,3,21,51,5,4,30,238,74]),([w5,w0,w2,w3,w1,w4,w313,w6],[78,10,1,7,15,12,8,239,25,5,13,14,3,6,91,77,244,237]),([w5,w0,w2,w3,w1,w4,w6,w330],[78,12,7,1,2,15,239,4,25,5,22,16,8,14,87,84,77]),([w5,w0,w2,w3,w10,w4,w113,w6],[78,10,1,32,52,8,30,253,11,26,6,2,73,27,246]),([w5,w0,w2,w3,w10,w4,w6,w118],[78,14,32,2,11,5,37,16,52,1,8,62,237,27,260]),([w5,w0,w2,w3,w1,w4,w6,w333],[79,3,12,1,7,10,17,15,19,252,5,13,25,14,6,91,247]),([w5,w0,w2,w3,w1,w4,w314,w6],[78,30,8,6,25,7,14,277,10,13,1,2,15,3,84]),([w5,w0,w2,w3,w1,w4,w320,w6],[79,10,17,4,1,7,3,32,43,237,11,20,2,91,84,243]),([w5,w0,w2,w3,w1,w77,w26,w6],[78,6,22,8,25,7,10,12,248,1,2,15,13,77,244]),([w5,w0,w2,w3,w1,w77,w9,w6],[79,10,17,4,1,7,3,18,6,237,2,37,77,81,78,243]),([w5,w0,w23,w3,w10,w4,w6,w11],[237,19,2,1,6,7,15,3,238,14,27,5,8,20,39,145,113,78]),([w5,w0,w94,w3,w1,w4,w6,w47],[237,34,53,1,6,2,7,15,19,3,5,11,238,4,12,81,0]),([w5,w0,w2,w3,w1,w4,w117,w6],[248,18,8,1,6,5,56,7,10,28,2,239,13,3,80]),([w5,w0,w23,w3,w1,w4,w26,w6],[78,21,1,8,7,15,37,26,5,248,13,3,6,252]),([w5,w0,w2,w3,w1,w18,w6,w16],[237,8,18,24,1,7,5,6,14,11,239,22,2,4,40,77]),([w5,w0,w23,w3,w1,w4,w6,w16],[78,12,8,15,25,7,6,20,5,238,237,1,4,24,79,0]),([w5,w0,w2,w3,w1,w4,w319,w6],[75,10,9,4,18,3,1,2,248,74,76,56,6]),([w5,w0,w94,w3,w1,w4,w6,w16],[78,22,8,12,25,7,238,15,5,1,237,4,14,16,24]),([w5,w0,w134,w3,w1,w4,w9,w6],[73,6,79,7,3,17,5,4,30,26,237,10,74,0]),([w5,w0,w2,w3,w1,w18,w9,w6],[75,10,9,4,3,1,2,237,18,74,76,6,79,77]),([w5,w0,w23,w3,w1,w4,w9,w6],[79,6,17,13,11,1,7,4,237,59,21,26,3,24,73,81,74,243]),([w5,w0,w106,w3,w1,w4,w9,w6],[79,10,17,4,11,3,7,1,237,5,18,26,24,6,81,243]),([w5,w0,w2,w3,w1,w18,w117,w6],[248,18,8,1,6,5,7,56,10,28,2,239,13,3,74]),([w5,w0,w2,w3,w1,w18,w6,w11],[75,3,12,1,9,2,4,237,16,74,184,25,21,79,245]),([w5,w0,w256,w3,w1,w4,w6,w11],[74,3,20,7,2,238,6,1,12,247,15,25,5,82,80]),([w5,w0,w23,w3,w1,w4,w6,w47],[237,34,53,1,6,2,7,15,19,3,5,11,238,4,20,12,81,0]),([w5,w0,w94,w3,w1,w4,w6,w11],[79,3,12,1,7,238,2,19,15,13,25,14,5,6,81]),([w5,w0,w106,w3,w1,w4,w6,w11],[79,3,12,1,7,17,19,5,4,21,11,237,15,20,81,143,252])]
noncomputable def mtop_G8x22:=[([w0,w73,w2,w3,w1,w4,w9,w6],[83,10,9,13,4,2,237,5,38,43,6,3,149,242,0]),([w0,w74,w2,w3,w1,w4,w6,w11],[83,3,19,1,9,12,238,23,2,6,13,8,81]),([w0,w2,w3,w1,w4,w15,w118],[78,75,13,32,12,17,29,1,4,59,11,85,3,16,237,289]),([w0,w2,w3,w1,w36,w6,w15,w8],[237,31,18,1,5,2,9,4,88,25,15,19,20,3,240,0]),([w0,w2,w3,w1,w18,w6,w15],[75,9,29,17,4,1,3,18,14,6,16,254,74,2,22,48]),([w0,w23,w3,w1,w4,w6,w15],[79,78,12,7,13,1,20,6,59,17,3,4,15,58,74,240,82,0])]
noncomputable def mtop_G8x23:=[([w5,w0,w3,w1,w4,w13,w18,w6],[75,41,17,9,4,18,3,11,1,239,5,33,257]),([w5,w0,w2,w3,w1,w87,w6,w47],[237,34,53,1,6,7,2,15,19,3,5,11,17,4,12,238,73,0]),([w5,w0,w2,w3,w1,w87,w6,w11],[237,53,12,2,7,1,15,6,3,11,5,16,238,4,76,73,0]),([w7,w3,w1,w4,w20,w13,w6],[73,6,3,15,161,4,2,49,9,41,77,75,74,238,0]),([w0,w2,w3,w1,w4,w67,w6],[6,13,30,27,7,14,8,75,5,44,24,10,242,11,1,4,2,288,80,37,3,35,74,237,0]),([w5,w0,w32,w3,w1,w4,w6,w16],[73,7,8,26,44,25,15,78,237,4,5,16,0]),([w5,w0,w32,w3,w1,w4,w9,w6],[73,6,75,7,3,17,5,4,37,26,237,10,74,0]),([w5,w0,w32,w3,w1,w4,w6,w11],[83,26,3,2,7,4,74,16,237,15,25,5,251,0])]
noncomputable def mtop_G8x24:=[([w0,w7,w2,w3,w1,w4,w6,w99],[73,7,6,19,15,247,13,2,14,5,3,12,81,74]),([w0,w7,w2,w3,w1,w4,w40,w6],[237,28,4,38,10,7,2,239,1,6,5,75,3,73,0]),([w0,w7,w2,w3,w1,w4,w6,w33],[237,13,19,6,23,7,2,1,10,252,81,20,3,12,86]),([w0,w7,w2,w3,w1,w4,w25,w6],[73,6,237,28,4,7,5,2,3,12,10,105,81,0]),([w0,w7,w2,w3,w1,w36,w6,w8],[73,14,15,4,7,2,237,19,5,45,21,17,20,3,0]),([w5,w0,w2,w3,w1,w4,w304,w6],[237,34,35,6,1,7,2,15,11,4,10,242,5,3,12,77,90,80,85,0]),([w5,w0,w2,w3,w1,w4,w6,w335],[246,29,4,32,11,26,2,1,8,31,5,20,30,21,3,91,87,85,92,84,253]),([w5,w0,w2,w3,w1,w4,w306,w6],[237,34,52,6,68,1,2,32,11,8,4,24,10,25,35,85,77,91,90,243]),([w5,w0,w2,w3,w176,w4,w6,w11],[79,31,12,1,238,15,9,2,19,25,14,5,6,3,81]),([w5,w0,w2,w3,w109,w4,w9,w6],[79,21,17,4,30,11,3,237,1,7,2,37,26,46,24,6,73,81,245]),([w5,w0,w2,w3,w10,w4,w6,w33],[237,1,7,2,15,19,6,3,10,8,27,252,5,73,20,12,86,78]),([w5,w0,w2,w3,w1,w4,w321,w6],[237,34,35,18,1,2,7,29,11,5,24,249,13,3,40,33,90,80,84,77,93,0]),([w5,w0,w2,w3,w1,w4,w6,w336],[247,6,13,19,1,7,2,14,10,8,15,11,22,30,4,91,87,85,243]),([w5,w0,w2,w3,w1,w4,w317,w6],[237,6,1,18,8,5,24,43,7,53,10,2,239,4,26,22,80,77,0]),([w5,w0,w2,w3,w1,w40,w6,w8],[237,1,18,2,7,35,5,34,69,29,4,24,17,25,19,20,3,33,77,264,0]),([w5,w0,w2,w3,w1,w4,w37,w6],[237,8,24,22,5,6,11,10,28,7,239,27,1,2,141]),([w5,w240,w2,w3,w1,w4,w6,w33],[246,6,35,19,1,2,7,5,4,15,24,11,20,3,10,237,81,86]),([w5,w0,w106,w3,w1,w4,w6,w33],[246,6,1,35,19,2,7,5,4,15,24,11,20,3,10,237,81,78]),([w5,w0,w2,w265,w1,w4,w6,w33],[246,6,1,19,35,2,7,5,4,15,24,11,20,3,10,237,73,86,78]),([w5,w0,w2,w3,w22,w4,w25,w6],[237,34,35,6,1,7,2,5,11,4,24,10,17,3,45,139,76,73,130,243,245,0]),([w5,w0,w23,w3,w1,w4,w6,w33],[246,6,1,35,19,2,7,5,4,15,24,11,20,3,21,237,81,78]),([w5,w0,w2,w3,w1,w25,w6,w8],[237,1,35,7,2,12,5,29,25,173,3,4,21,77,241])]
noncomputable def mtop_G8x25:=[([w7,w2,w3,w1,w4,w89,w6],[31,23,6,19,7,2,1,245,14,5,22,4,80,237,46,12,17,3,30,21,238,82,0]),([w0,w12,w3,w1,w4,w13,w6],[75,9,41,23,4,28,1,3,8,2,6,20,73,26,99,74,239,0]),([w0,w2,w3,w1,w26,w6,w15,w8],[248,18,1,7,2,14,29,27,8,15,240,3,78,0]),([w0,w2,w3,w1,w9,w6,w15,w8],[237,31,5,18,1,2,24,4,9,11,29,17,147,3,75,254,0]),([w5,w0,w2,w3,w1,w4,w186,w6],[73,7,22,8,25,237,4,14,15,78,5,12,21,0]),([w5,w0,w2,w3,w1,w4,w189,w6],[74,3,12,7,2,237,23,4,19,17,25,14,5,245,91,87,85,0]),([w5,w0,w2,w3,w1,w4,w316,w6],[73,6,1,7,237,13,10,17,74,14,3,4,12,84]),([w5,w48,w2,w3,w1,w4,w6,w33],[246,6,35,19,1,2,7,5,4,15,24,11,20,3,21,237,81,86])]
noncomputable def mtop_D8:=(BN (BN (BN (BN (BL mtop_G8x0) (BN (BL mtop_G8x1) (BL mtop_G8x2))) (BN (BN (BL mtop_G8x3) (BL mtop_G8x4)) (BL mtop_G8x5))) (BN (BN (BL mtop_G8x6) (BL mtop_G8x7)) (BN (BL mtop_G8x8) (BN (BN (BL mtop_G8x9) (BL mtop_G8x10)) (BL mtop_G8x11))))) (BN (BN (BN (BL mtop_G8x12) (BL mtop_G8x13)) (BN (BN (BL mtop_G8x14) (BL mtop_G8x15)) (BN (BL mtop_G8x16) (BL mtop_G8x17)))) (BN (BN (BL mtop_G8x18) (BL mtop_G8x19)) (BN (BN (BN (BL mtop_G8x20) (BL mtop_G8x21)) (BL mtop_G8x22)) (BN (BL mtop_G8x23) (BN (BL mtop_G8x24) (BL mtop_G8x25)))))))
set_option maxHeartbeats 0 in theorem mtop_C8x0 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x0 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x1 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x1 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x2 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x2 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x3 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x3 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x4 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x4 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x5 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x5 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x6 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x6 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x7 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x7 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x8 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x8 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x9 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x9 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x10 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x10 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x11 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x11 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x12 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x12 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x13 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x13 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x14 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x14 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x15 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x15 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x16 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x16 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x17 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x17 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x18 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x18 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x19 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x19 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x20 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x20 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x21 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x21 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x22 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x22 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x23 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x23 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x24 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x24 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x25 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x25 = true := rfl
theorem mtop_I8 : LevelNT false mtop_T 8 mtop_D8 := (LN (LN (LN (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x0) (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x1) (LL mtop_B mtop_W mtop_I7 mtop_C8x2))) (LN (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x3) (LL mtop_B mtop_W mtop_I7 mtop_C8x4)) (LL mtop_B mtop_W mtop_I7 mtop_C8x5))) (LN (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x6) (LL mtop_B mtop_W mtop_I7 mtop_C8x7)) (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x8) (LN (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x9) (LL mtop_B mtop_W mtop_I7 mtop_C8x10)) (LL mtop_B mtop_W mtop_I7 mtop_C8x11))))) (LN (LN (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x12) (LL mtop_B mtop_W mtop_I7 mtop_C8x13)) (LN (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x14) (LL mtop_B mtop_W mtop_I7 mtop_C8x15)) (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x16) (LL mtop_B mtop_W mtop_I7 mtop_C8x17)))) (LN (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x18) (LL mtop_B mtop_W mtop_I7 mtop_C8x19)) (LN (LN (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x20) (LL mtop_B mtop_W mtop_I7 mtop_C8x21)) (LL mtop_B mtop_W mtop_I7 mtop_C8x22)) (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x23) (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x24) (LL mtop_B mtop_W mtop_I7 mtop_C8x25)))))))
noncomputable def mtop_G9x0:=[([w0,w12,w2,w3,w1,w4,w6],[6,13,19,7,1,23,8,74,24,10,2,14,81,3,4,76,234,32,5,233,101,0]),([w5,w0,w53,w2,w3,w1,w4,w26,w6],[78,21,1,22,8,7,248,13,32,2,25,14,46,6,12,244,152,0]),([w5,w0,w53,w2,w3,w1,w4,w6,w16],[78,8,22,25,12,47,32,20,237,1,24,267,2,9,4,55,127,84]),([w5,w0,w53,w2,w3,w1,w4,w9,w6],[79,17,21,47,11,1,13,237,18,2,9,37,26,46,3,24,6,245,119,81,0]),([w5,w0,w53,w2,w3,w1,w4,w6,w11],[79,17,3,1,20,12,11,47,32,237,2,9,13,251,46,110,81]),([w5,w0,w255,w2,w3,w1,w4,w6,w16],[78,8,22,25,14,7,55,24,1,15,237,4,267,2,47,16]),([w5,w0,w253,w2,w3,w1,w4,w9,w6],[79,10,17,31,11,4,237,1,18,2,37,26,25,109,3,24,6,81]),([w5,w0,w23,w2,w3,w1,w4,w6,w11],[79,17,3,1,20,12,11,47,32,46,237,2,13,251,81,94]),([w0,w53,w2,w3,w1,w4,w6,w15],[79,78,32,12,47,20,17,1,13,18,25,9,104,3,6,58,253,85,0]),([w5,w0,w44,w2,w3,w10,w4,w6],[78,1,8,26,46,52,15,10,27,2,16,37,98,11,6,241,237,175,0]),([w5,w0,w2,w3,w1,w4,w6,w192],[82,77,66,29,1,15,4,7,209,19,5,3,45,25,12,8,79,14,61,247,0]),([w5,w0,w2,w3,w1,w4,w6,w119],[77,1,7,75,2,32,5,4,11,45,8,16,73,3,25,12,21,14,79,247,74,186,97,0]),([w5,w0,w257,w2,w3,w1,w4,w6,w8],[244,32,66,29,25,31,20,1,9,30,21,3,4,253,2,8,19,123,78,79,237]),([w5,w0,w2,w3,w22,w1,w36,w4,w6],[237,35,1,7,2,18,34,6,5,4,11,10,74,17,3,24,153,73,169,76,102,243,245,0])]
noncomputable def mtop_G9x1:=[([w5,w0,w44,w2,w3,w1,w4,w26,w6],[78,10,1,8,32,52,26,248,2,11,13,46,6,37,244,73,84,0]),([w5,w0,w44,w2,w3,w1,w4,w6,w16],[78,26,8,25,32,62,237,4,1,2,24,260,11,47,16,76,0]),([w5,w0,w44,w2,w3,w1,w4,w9,w6],[76,10,4,237,2,11,52,1,46,17,26,59,25,24,74,109,85]),([w5,w0,w44,w2,w3,w1,w4,w6,w11],[75,52,26,1,17,4,237,11,2,46,32,16,25,251,76,82]),([w5,w0,w2,w3,w4,w25,w6],[77,6,1,7,2,5,11,15,172,28,4,10,8,3,12,45,73,105,31,130,0]),([w5,w0,w2,w3,w1,w4,w6,w8,w99],[241,1,7,30,29,8,25,5,4,15,19,2,3,238,20,77]),([w5,w0,w2,w3,w1,w4,w6,w8,w33],[253,30,25,7,29,4,2,1,8,15,3,238,5,19,20,111,122,77,237,251,0]),([w0,w7,w2,w3,w1,w4,w6,w8],[31,23,7,19,73,1,2,22,21,5,17,244,10,4,20,30,122,129,3,75,238,82,128,270,282,0]),([w0,w44,w2,w3,w1,w4,w6,w15],[75,78,52,26,1,17,32,4,29,59,11,16,85,260,89,0]),([w5,w0,w2,w3,w1,w4,w16,w8],[77,8,7,1,55,32,164,11,20,10,4,21,5,22,244,2,239,25,19,47,30,6,73,270,0]),([w5,w0,w2,w3,w4,w9,w6,w11],[31,6,1,8,5,43,23,237,30,7,4,165,11,21,2,26,37,33,238,24,27,57,46,77,73,251,0])]
noncomputable def mtop_G9x2:=[([w7,w2,w3,w1,w4,w20,w6],[80,6,31,28,22,7,2,10,15,4,73,5,19,1,30,161,82,3,43,77,74,0]),([w5,w0,w2,w3,w1,w29,w4,w6,w16],[73,8,7,44,12,6,237,4,23,25,14,5,16,78,112,75,0]),([w5,w0,w2,w3,w1,w29,w4,w9,w6],[75,73,6,17,3,9,4,237,74,71,10,100,82,0]),([w5,w0,w2,w3,w1,w29,w4,w6,w11],[83,3,12,74,9,2,16,4,21,23,237,97,82,73,0]),([w5,w0,w2,w1,w19,w4,w6],[6,1,18,8,5,75,13,7,16,11,22,2,14,10,74,118,27,37,79,12,33,92,77,0]),([w7,w2,w3,w1,w29,w4,w6],[80,14,3,6,7,23,2,10,38,75,16,5,1,4,73,17,54,12,82,91,0]),([w5,w2,w3,w1,w45,w4,w6],[80,7,22,6,14,3,10,25,76,5,16,89,78,4,12,30,23,73,90,85,0]),([w5,w0,w2,w3,w1,w175,w4,w6],[75,17,9,23,4,3,19,12,80,22,73,6,30,50,238,89,87,84,0]),([w5,w0,w2,w3,w1,w4,w20,w6,w16],[73,7,22,8,6,28,4,5,78,239,19,2,15,30,116,237,0]),([w5,w0,w2,w3,w1,w4,w20,w9,w6],[73,6,17,7,3,5,30,4,117,2,10,74,75,79,238,237,239,0]),([w5,w0,w2,w3,w1,w4,w20,w6,w11],[74,7,3,43,2,238,23,6,19,28,17,11,32,5,82,4,75,80,79,0]),([w5,w0,w2,w1,w10,w4,w6,w16],[1,6,19,8,5,44,4,285,9,24,3,11,40,237,225,14,2,22,47,75,74,118,77,286,0]),([w5,w0,w3,w22,w1,w75,w4,w6],[75,17,9,10,1,4,18,3,16,14,6,74,2,22,239,33,241,0])]
noncomputable def mtop_G9x3:=[([w5,w0,w2,w3,w1,w10,w4,w6,w78],[73,17,57,7,1,78,12,36,237,74,14,22,16,96,92,0]),([w5,w0,w2,w3,w1,w4,w6,w78,w8],[73,30,31,9,8,5,20,2,29,15,122,3,4,1,19,72,237,75,238,129,77,244,0]),([w0,w2,w3,w1,w10,w4,w6,w15],[27,7,14,78,2,29,1,3,6,5,75,44,16,11,96,12,237,88,22,74,138,0]),([w0,w2,w3,w22,w1,w4,w6,w15],[75,9,29,17,1,4,3,18,16,14,6,254,74,2,22,48,89,104,0]),([w0,w2,w3,w1,w4,w6,w15,w8],[31,30,27,7,129,29,19,5,275,11,23,2,4,240,1,20,58,3,77,79,22,18,138,236,80,75,271,260,0]),([w5,w0,w3,w14,w1,w4,w13,w6],[73,8,6,22,20,182,26,9,15,4,2,42,107,114,75,74,238,0]),([w5,w0,w2,w3,w1,w10,w4,w9,w6],[237,6,1,7,2,43,77,5,27,156,10,8,26,24,3]),([w5,w0,w2,w3,w1,w10,w4,w6,w11],[237,19,2,7,1,6,3,5,157,27,14,39,8,11,115,12,259,106,77,238,0]),([w5,w0,w2,w3,w1,w10,w4,w59,w6],[237,6,1,7,2,28,10,27,5,24,77,144,8]),([w5,w0,w2,w3,w1,w10,w4,w6,w47],[237,19,2,7,1,6,5,3,239,27,14,8,140,12,39,106,77,0]),([w5,w0,w2,w3,w22,w1,w4,w26,w6],[248,8,18,1,7,6,56,10,2,28,5,13,239,3,73,152,74,162,0]),([w5,w0,w2,w3,w22,w1,w4,w6,w16],[237,34,8,7,1,18,5,53,6,19,239,22,25,2,4,40,24,127,132,0]),([w5,w0,w2,w3,w173,w1,w4,w6,w16],[237,8,34,7,27,18,6,1,5,53,19,239,22,2,63,12,24,0]),([w5,w0,w2,w3,w1,w4,w6,w16,w8],[238,7,22,25,8,15,1,2,20,5,11,4,77,47,282,30,237,239,164,132,241,0]),([w5,w0,w2,w3,w22,w1,w4,w9,w6],[75,10,9,4,1,3,2,237,18,74,76,24,6,119,109,79,245,0]),([w5,w0,w2,w3,w1,w4,w9,w6,w8],[241,1,29,7,4,18,5,8,25,3,2,21,77,11,30,238,73,167,75,103,124,249,0]),([w5,w0,w2,w3,w22,w1,w4,w6,w11],[75,3,12,1,9,2,4,237,16,74,194,25,39,110,94,79,251,239,0]),([w5,w0,w2,w3,w1,w4,w6,w11,w8],[238,7,33,25,2,3,20,5,1,8,61,15,11,31,4,39,198,79,77,122,76,115,124,244,237,0]),([w0,w7,w3,w1,w4,w13,w6],[13,6,23,28,9,73,1,8,125,20,22,4,26,134,114,3,49,41,75,74,0]),([w5,w0,w2,w3,w1,w140,w4,w6,w11],[251,3,6,1,7,8,15,4,2,11,12,21,238,14,5,33,73,94,0])]
noncomputable def mtop_G9x4:=[([w0,w3,w1,w4,w13,w6,w15],[13,22,27,6,75,9,28,29,4,18,1,15,134,104,20,88,107,11,3,26,51,82,74,0]),([w5,w0,w44,w2,w3,w1,w36,w4,w6],[245,52,6,1,26,8,5,32,4,11,237,2,25,74,46,24,10,84,0]),([w5,w0,w2,w3,w55,w1,w4,w6,w8],[249,25,7,29,3,2,18,19,1,21,5,8,4,241,11,45,20,73,75,123,0]),([w5,w0,w2,w3,w1,w176,w4,w6],[79,17,77,1,5,18,19,7,3,6,4,14,12,80,0]),([w5,w0,w3,w1,w4,w13,w6,w16],[77,8,22,1,6,5,9,212,25,28,132,4,73,26,20,238,15,2,239,82,76,0]),([w5,w0,w3,w1,w4,w13,w9,w6],[77,6,1,109,214,11,8,13,5,9,75,18,3,4,41,2,49,73,251,243,0]),([w5,w0,w3,w1,w4,w13,w6,w11],[3,1,8,6,26,75,9,23,4,238,11,21,94,215,2,20,27,28,57,73,33,114,74,259,251,0]),([w5,w0,w2,w3,w1,w109,w4,w6],[79,17,21,1,7,3,4,12,32,19,27,94,82,11,248,6,91,78,0]),([w5,w0,w2,w3,w14,w1,w4,w6,w8],[73,30,8,7,5,4,21,19,244,2,29,31,15,20,22,86,74,240,237,0]),([w5,w0,w2,w3,w137,w1,w4,w6],[78,8,27,22,12,7,6,1,15,132,16,30,237,21,219,79,244,0]),([w0,w2,w3,w22,w1,w83,w4,w6],[75,9,10,1,4,2,3,18,16,14,6,74,22,239,33,241,76,89,0]),([w5,w0,w3,w1,w4,w13,w6,w78],[73,8,57,3,32,20,9,29,4,26,179,1,45,2,107,75,134,114,74,238])]
noncomputable def mtop_G9x5:=[([w5,w0,w2,w14,w1,w10,w4,w6],[74,14,9,4,10,2,3,6,44,16,106,237,8,5,13,12,75,77,232,0]),([w5,w0,w53,w2,w3,w1,w36,w4,w6],[245,47,32,8,1,34,6,11,13,237,51,24,78,46,3,21,84,153,0]),([w0,w7,w2,w3,w1,w10,w4,w6],[19,6,7,73,1,2,3,75,5,12,54,96,10,237,106,14,128,113,80,77,0]),([w0,w7,w2,w3,w22,w1,w4,w6],[75,9,2,10,4,1,3,38,16,14,6,74,22,239,33,80,83,125,237,0]),([w0,w2,w3,w27,w1,w4,w6],[6,13,7,27,14,75,5,18,8,24,10,11,1,3,4,2,89,79,59,44,16,135,181,176,0]),([w5,w0,w2,w3,w172,w1,w4,w6],[75,9,43,1,4,10,80,3,33,16,73,22,6,30,87,89,84,74,237,0]),([w5,w0,w2,w3,w170,w1,w4,w6],[78,6,1,12,7,8,15,27,52,10,37,98,227,237,16,82,74,244,0]),([w5,w0,w2,w3,w1,w4,w77,w6],[82,30,6,8,3,1,20,220,123,11,4,2,241,15,27,22,78,267,79,251,0]),([w5,w0,w2,w3,w1,w52,w4,w6],[31,19,1,18,8,5,95,159,39,237,29,11,9,14,2,37,40,12,33,241,80,84,90,87,85,118,77,266,0]),([w5,w0,w2,w3,w173,w1,w4,w6],[75,9,2,12,1,95,18,4,10,3,33,74,16,76,90,80,84,118,237,241,0]),([w5,w0,w2,w3,w1,w19,w4,w6],[95,8,27,7,14,75,5,18,6,1,16,2,11,37,239,10,74,22,12,33,118,79,77,237,241,0]),([w5,w0,w2,w3,w1,w4,w18,w6],[18,6,1,8,75,5,13,11,7,10,2,239,4,22,74,103,27,79,37,3,93,33,77,241,84,102,251,0]),([w5,w0,w2,w3,w22,w1,w18,w6],[75,9,2,10,1,4,18,3,16,14,6,74,22,239,33,241,76,0])]
noncomputable def mtop_G9x6:=[([w5,w0,w2,w3,w1,w29,w10,w4,w6],[75,73,17,6,12,9,16,36,74,237,67,108,82,0]),([w5,w0,w2,w3,w275,w1,w4,w6],[76,86,6,9,89,3,12,15,16,1,4,30,10,238,80,84,87,0]),([w5,w0,w2,w3,w278,w1,w4,w6],[75,9,21,1,3,4,80,12,22,16,15,238,6,30,87,89,84,0]),([w5,w0,w2,w3,w1,w4,w6,w8,w334],[73,30,7,4,65,5,8,2,241,1,29,15,3,20,77,240]),([w5,w0,w2,w3,w14,w1,w4,w9,w6],[73,8,7,10,237,26,42,4,30,5,13,74,86,77,0]),([w5,w0,w2,w3,w14,w1,w4,w6,w11],[74,7,12,2,238,23,4,42,14,16,247,8,13,5,82,80,86,0]),([w5,w0,w3,w1,w10,w4,w13,w6],[77,6,1,98,211,27,8,28,5,9,20,36,75,44,26,2,22,73,259,250,0]),([w5,w0,w3,w22,w1,w4,w13,w6],[75,17,9,41,1,4,18,28,3,5,20,6,27,11,22,239,33,257,134,84,0]),([w0,w2,w3,w108,w1,w4,w6,w15],[75,88,9,1,2,4,3,15,18,16,74,89,104,0]),([w5,w0,w3,w1,w4,w13,w6,w8],[77,49,1,21,216,13,9,5,25,2,123,29,4,3,238,73,8,15,11,257,82,76,0]),([w5,w0,w2,w3,w1,w10,w112,w4,w6],[73,6,17,237,14,7,5,50,74,25,22,12,108,78,106,77,0]),([w5,w2,w3,w22,w1,w45,w4,w6],[79,10,2,18,4,14,1,9,3,16,6,76,74,22,239,33,241,89,0]),([w5,w0,w2,w22,w1,w19,w4,w6],[75,9,2,10,1,4,18,3,16,6,14,74,22,33,239,241,76,0]),([w5,w0,w2,w3,w108,w1,w4,w6,w11],[75,3,12,1,9,2,238,11,15,16,17,6,21,76,74,94,79]),([w5,w0,w2,w1,w4,w39,w6],[77,6,1,32,2,9,11,5,201,28,4,10,12,3,170,73,146,45,90,84,0])]
noncomputable def mtop_G9x7:=[([w0,w7,w2,w3,w1,w36,w4,w6],[73,6,31,32,28,2,9,5,3,4,12,10,237,126,45,80,125,0]),([w5,w0,w2,w3,w1,w10,w4,w20,w6],[73,6,17,7,28,5,22,10,74,78,106,2,43,19,239,77,238,266,237,0]),([w5,w0,w2,w3,w1,w4,w40,w9,w6],[237,35,6,1,7,2,18,5,24,43,4,11,10,102,26,3,119,109,77,243,245,0]),([w5,w0,w53,w2,w3,w1,w10,w4,w6],[79,17,20,27,6,7,12,1,50,237,44,78,2,3,98,96,81,241,245,0]),([w5,w0,w2,w3,w1,w4,w6,w16,w99],[239,8,5,32,11,1,55,7,14,22,16,2,77,25,4,47,12,238,78,247]),([w5,w0,w2,w3,w1,w4,w9,w6,w33],[237,35,6,1,7,2,18,5,4,43,24,11,10,17,26,3,252,124,100,117,77,0]),([w5,w0,w2,w3,w1,w18,w6],[6,1,18,8,5,75,13,7,16,11,22,2,14,10,4,74,103,27,79,37,3,12,33,93,0]),([w5,w0,w23,w3,w1,w4,w6],[82,6,8,3,19,142,27,7,12,1,37,2,5,4,21,79,15,11,20,78,0]),([w5,w0,w2,w3,w1,w4,w6,w11,w33],[237,35,1,7,2,19,6,15,238,3,12,25,5,13,20,124,120,115,0])]
noncomputable def mtop_G9x8:=[([w5,w0,w2,w3,w1,w10,w4,w6,w8],[241,1,7,29,19,2,27,5,44,21,8,3,22,20,238,77,73,111,86,0]),([w5,w0,w2,w3,w1,w4,w26,w6,w11],[248,8,7,1,15,6,56,28,3,2,11,21,5,238,13,73,148,0]),([w5,w0,w2,w3,w1,w4,w9,w6,w16],[237,8,7,1,18,24,6,5,43,77,25,2,53,4,26,112,74,0]),([w5,w0,w2,w3,w1,w4,w6,w16,w11],[237,34,8,7,1,15,24,11,238,2,6,4,115,5,19,33,112,116,0]),([w5,w0,w2,w3,w1,w4,w6,w16,w47],[237,34,8,7,1,15,24,6,238,25,2,19,22,5,4,63,112,116,77,0]),([w5,w0,w2,w3,w1,w4,w9,w59,w6],[237,6,1,7,2,35,18,5,77,25,24,10,13,43,26,3,73,144,100]),([w5,w0,w2,w3,w1,w4,w9,w6,w11],[237,3,6,1,7,2,43,5,4,165,11,21,8,26,24,251,117,77,124,0]),([w5,w0,w2,w3,w22,w1,w4,w6,w8],[241,1,7,4,29,18,2,19,5,25,33,8,3,50,20,237,73,129,123,95,254,0]),([w5,w0,w2,w3,w1,w4,w6,w11,w47],[237,34,1,7,2,53,15,6,19,3,238,25,5,4,12,140,97,120,0]),([w5,w0,w2,w3,w1,w4,w6,w78,w16],[73,7,22,8,14,237,4,57,5,16,1,78,12,116,127,92]),([w5,w0,w2,w3,w1,w4,w9,w6,w78],[73,57,17,7,1,5,3,237,4,26,74,30,10,119,0]),([w5,w0,w2,w3,w1,w4,w6,w78,w11],[74,3,12,7,2,238,23,57,14,16,33,82,1,247,5,110,80]),([w5,w0,w2,w3,w1,w4,w6,w16,w329],[73,8,7,22,27,14,237,6,5,16,1,12,78,77]),([w5,w0,w2,w3,w1,w4,w9,w116,w6],[73,6,17,7,3,5,237,4,26,74,30,10,100,117,0]),([w5,w0,w2,w3,w1,w4,w6,w11,w332],[74,3,12,7,2,238,6,1,14,16,247,15,25,5,80,97,120,78,0])]
noncomputable def mtop_G9x9:=[([w0,w2,w3,w1,w4,w26,w6,w15],[88,11,32,55,1,7,2,18,78,31,5,14,3,56,8,248,6,51,35,29,73,75,256,0]),([w0,w2,w3,w1,w4,w6,w15,w16],[27,7,22,14,78,2,4,60,127,5,24,237,11,6,1,18,16,88,15,75,47,253,138,0]),([w0,w2,w3,w1,w4,w9,w6,w15],[13,6,7,27,75,2,1,18,5,26,4,237,29,11,37,119,3,88,74,24,79,0]),([w0,w2,w3,w1,w4,w6,w15,w11],[3,12,27,7,75,2,23,4,1,240,5,6,11,16,17,48,110,74,79,14,42,88,177,237,174,0]),([w5,w0,w32,w3,w1,w4,w6],[82,89,26,44,10,4,7,3,6,73,16,80,5,37,15,74,0]),([w5,w0,w44,w2,w3,w1,w10,w4,w6],[78,26,1,6,52,241,2,17,25,46,16,237,11,36,76,74,175,98]),([w5,w0,w251,w2,w3,w1,w10,w4,w6],[79,17,46,11,14,16,1,241,44,2,27,52,237,6,12,36,78,81,98])]
noncomputable def mtop_G9x10:=[([w5,w0,w2,w3,w22,w1,w10,w4,w6],[75,9,2,12,1,16,6,36,239,44,74,237,76,96,98,79,0]),([w5,w0,w2,w3,w1,w52,w10,w4,w6],[237,19,2,7,1,29,27,3,241,5,14,40,8,12,39,159,95,96,98,0]),([w5,w0,w2,w3,w22,w1,w19,w4,w6],[75,9,2,16,6,1,14,18,22,95,239,74,33,0]),([w5,w0,w2,w3,w22,w1,w4,w18,w6],[75,9,10,4,1,18,3,2,239,33,74,76,241,0]),([w7,w2,w3,w14,w1,w4,w6],[80,32,7,10,14,2,4,128,1,42,30,31,5,136,168,82,22,12,16,74,0]),([w5,w0,w2,w3,w1,w4,w20,w6,w8],[73,30,4,7,8,5,21,2,244,3,29,15,122,238,74,0]),([w5,w0,w2,w50,w1,w4,w6,w8],[77,30,1,206,9,5,25,31,2,29,21,19,244,15,20,3,4,73,151,35,11,241,86,78,238,0]),([w5,w0,w3,w1,w29,w4,w13,w6],[75,73,17,4,23,9,28,20,3,26,99,0]),([w0,w7,w2,w3,w108,w1,w4,w6],[75,73,2,15,9,16,3,4,1,21,12,74,80,77,125,0]),([w5,w0,w2,w3,w82,w1,w4,w6],[86,89,14,32,46,31,5,30,4,19,237,7,3,80,25,23,12,21,74,84,246,238,0]),([w5,w0,w2,w3,w55,w1,w4,w6],[75,9,2,10,1,3,4,18,16,14,6,74,22,239,103,33,77,241,76,80,84,0]),([w5,w0,w2,w3,w1,w29,w4,w6,w8],[73,31,18,8,9,5,25,23,20,2,29,11,21,3,4,271,19,50,75,237,111,244,0]),([w5,w0,w2,w1,w4,w26,w6,w16],[77,31,6,1,8,32,11,5,7,248,223,28,4,22,12,2,47,55,3,73,0])]
noncomputable def mtop_G9x11:=[([w5,w0,w2,w3,w1,w26,w6,w8],[77,1,7,14,2,32,29,11,189,31,5,22,248,19,21,8,25,73,20,3,12,241,0]),([w5,w0,w2,w3,w1,w9,w6,w8],[31,1,8,18,19,7,29,237,5,24,27,167,21,4,37,3,12,241,2,11,20,75,74,103,0]),([w5,w48,w2,w3,w1,w4,w6,w11],[3,12,8,7,75,1,6,32,5,19,27,238,2,4,11,33,21,97,120,79,14,237,82,86,0]),([w5,w0,w2,w3,w1,w36,w4,w6,w11],[237,35,1,7,2,15,34,6,4,11,5,12,21,238,3,110,73,126,94,0]),([w0,w2,w3,w1,w36,w4,w6,w15],[88,32,11,55,1,4,7,2,18,28,237,5,3,29,6,17,31,51,12,34,256,89,104,73,253,0]),([w0,w7,w2,w3,w1,w4,w26,w6],[73,6,32,28,31,2,7,5,56,22,10,248,148,3,80,77,75,0]),([w0,w7,w2,w3,w1,w4,w6,w16],[23,7,19,55,4,73,1,2,22,14,237,24,127,5,116,128,47,6,30,75,267,77,82,238,0]),([w0,w7,w2,w3,w1,w4,w9,w6],[6,13,43,7,73,1,2,75,5,4,38,119,237,3,10,37,26,24,117,80,77,82,0]),([w0,w7,w2,w3,w1,w4,w6,w11],[13,19,7,6,23,75,1,2,12,238,5,3,120,17,4,33,21,110,14,237,82,73,0]),([w5,w0,w2,w3,w1,w4,w113,w6],[82,10,8,30,31,224,11,4,109,6,26,253,1,2,3,15,27,78,241,251,0]),([w5,w0,w2,w3,w1,w4,w6,w118],[82,8,31,19,62,222,94,12,1,11,4,37,248,2,3,61,15,27,260,77,74,0]),([w5,w0,w2,w3,w10,w4,w9,w6],[77,6,1,7,2,5,11,156,30,237,52,10,26,22,8,27,43,37,24,73,78,0]),([w5,w0,w2,w3,w10,w4,w6,w11],[1,7,115,14,2,23,157,19,6,237,22,5,11,52,39,8,33,27,238,57,46,78,259,0]),([w5,w0,w2,w3,w1,w4,w59,w6],[77,6,1,7,2,5,144,11,10,237,18,28,31,8,37,24,73,87,85,84,0]),([w5,w0,w2,w3,w1,w4,w6,w47],[1,6,19,7,140,23,237,3,8,5,11,4,14,40,2,12,22,238,27,47,21,87,85,77,80,84,245,0]),([w5,w0,w23,w3,w1,w4,w6,w11],[3,12,1,8,6,79,7,23,5,19,238,11,2,47,33,13,20,46,142,27,57,237,21,78,82,251,0]),([w5,w0,w44,w2,w3,w1,w4,w6,w8],[244,52,61,1,8,32,20,25,2,29,4,11,5,37,260,78,241,76,0])]
noncomputable def mtop_G9x12:=[([w0,w133,w2,w3,w1,w4,w6,w15],[78,31,30,25,29,79,14,9,6,1,3,4,15,18,16,89,85,104,73,240,0]),([w5,w0,w133,w2,w3,w1,w4,w6,w11],[79,66,31,1,12,61,4,65,9,237,15,2,14,3,16,81,94,77,0]),([w5,w0,w2,w3,w1,w4,w6,w99],[77,8,6,1,7,32,247,5,25,19,31,45,2,14,10,3,12,185,11,4,73,76,87,85,0]),([w5,w0,w2,w3,w1,w4,w40,w6],[28,31,6,1,18,8,5,237,102,11,10,7,22,4,2,249,77,27,37,3,24,33,103,80,84,90,87,85,239,0]),([w5,w0,w2,w3,w1,w4,w6,w33],[31,6,1,8,5,19,124,30,237,11,10,7,12,2,23,20,3,4,238,27,87,85,92,80,84,246,0]),([w5,w2,w3,w1,w4,w183,w6],[80,77,6,7,32,14,5,19,89,3,12,25,200,4,45,74,90,85,78,76,0]),([w5,w0,w2,w3,w1,w4,w25,w6],[77,6,1,7,2,5,11,172,3,237,4,12,28,10,8,31,73,105,130,85,102,97,0]),([w5,w0,w2,w3,w1,w36,w6,w8],[77,1,14,32,2,7,29,4,205,25,5,237,21,8,19,20,3,45,73,69,11,31,12,249,0]),([w5,w0,w3,w1,w4,w20,w13,w6],[73,6,8,3,49,4,9,180,2,15,114,41,75,107,74,238,0]),([w5,w0,w2,w3,w1,w4,w89,w6],[80,7,22,14,4,46,11,237,5,19,23,89,31,6,12,126,73,3,30,21,78,74,84,245,238,0]),([w5,w0,w53,w2,w3,w1,w4,w6,w8],[244,32,8,47,25,1,20,61,30,2,9,3,58,253,13,19,129,84,78,76,237,0])]
noncomputable def mtop_D9:=(BN (BN (BN (BN (BL mtop_G9x0) (BL mtop_G9x1)) (BL mtop_G9x2)) (BN (BL mtop_G9x3) (BN (BL mtop_G9x4) (BL mtop_G9x5)))) (BN (BN (BL mtop_G9x6) (BN (BL mtop_G9x7) (BN (BL mtop_G9x8) (BL mtop_G9x9)))) (BN (BL mtop_G9x10) (BN (BL mtop_G9x11) (BL mtop_G9x12)))))
set_option maxHeartbeats 0 in theorem mtop_C9x0 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x0 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C9x1 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x1 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C9x2 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x2 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C9x3 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x3 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C9x4 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x4 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C9x5 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x5 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C9x6 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x6 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C9x7 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x7 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C9x8 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x8 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C9x9 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x9 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C9x10 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x10 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C9x11 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x11 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C9x12 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x12 = true := rfl
theorem mtop_I9 : LevelNT false mtop_T 9 mtop_D9 := (LN (LN (LN (LN (LL mtop_B mtop_W mtop_I8 mtop_C9x0) (LL mtop_B mtop_W mtop_I8 mtop_C9x1)) (LL mtop_B mtop_W mtop_I8 mtop_C9x2)) (LN (LL mtop_B mtop_W mtop_I8 mtop_C9x3) (LN (LL mtop_B mtop_W mtop_I8 mtop_C9x4) (LL mtop_B mtop_W mtop_I8 mtop_C9x5)))) (LN (LN (LL mtop_B mtop_W mtop_I8 mtop_C9x6) (LN (LL mtop_B mtop_W mtop_I8 mtop_C9x7) (LN (LL mtop_B mtop_W mtop_I8 mtop_C9x8) (LL mtop_B mtop_W mtop_I8 mtop_C9x9)))) (LN (LL mtop_B mtop_W mtop_I8 mtop_C9x10) (LN (LL mtop_B mtop_W mtop_I8 mtop_C9x11) (LL mtop_B mtop_W mtop_I8 mtop_C9x12)))))
noncomputable def mtop_G10x0:=[([w5,w0,w2,w3,w1,w4,w20,w6],[80,7,22,6,31,28,10,4,77,15,89,5,30,19,87,180,82,3,43,91,90,74,0]),([w5,w0,w2,w3,w1,w4,w6,w78],[80,7,22,14,31,57,1,10,78,5,4,89,12,15,179,3,16,73,30,87,77,91,90,82,74,0]),([w5,w0,w2,w3,w14,w1,w4,w6],[80,7,22,6,31,16,92,5,14,89,15,12,10,87,82,182,4,77,42,30,91,90,74,0]),([w5,w0,w133,w2,w3,w1,w4,w6],[82,77,6,30,1,8,65,31,235,10,3,16,84,15,2,4,12,90,79,85,0]),([w5,w0,w44,w2,w3,w1,w4,w6],[82,8,6,52,26,1,229,27,19,15,46,2,11,4,37,84,76,10,78,0]),([w5,w0,w2,w3,w1,w29,w4,w6],[80,6,3,7,14,18,10,23,75,16,89,87,5,4,73,44,12,82,77,91,90,0]),([w5,w0,w2,w3,w1,w36,w4,w6],[77,6,1,7,2,32,11,31,5,199,28,10,8,3,4,12,73,126,169,45,90,80,84,0]),([w5,w0,w2,w3,w1,w4,w6,w8],[30,27,7,8,29,3,111,19,5,1,2,23,77,4,123,21,11,122,20,22,80,85,92,0]),([w5,w0,w2,w3,w1,w4,w26,w6],[77,6,1,7,2,32,11,5,193,28,31,22,10,8,12,73,148,162,3,92,80,0]),([w5,w0,w2,w3,w1,w4,w6,w16],[8,7,23,1,19,6,112,92,11,30,24,5,132,116,4,14,77,2,40,22,80,85,0]),([w5,w0,w2,w3,w1,w4,w9,w6],[6,1,13,7,8,100,11,26,5,18,4,10,77,109,2,117,3,27,43,37,24,80,85,0]),([w5,w0,w2,w3,w1,w4,w6,w11],[3,12,1,7,2,6,23,177,19,11,5,94,4,115,8,120,27,57,14,33,21,87,80,85,77,0]),([w5,w0,w53,w2,w3,w1,w4,w6],[82,6,8,32,20,3,1,11,218,47,12,2,27,22,21,84,79,30,78,90,0]),([w5,w0,w2,w3,w108,w1,w4,w6],[77,6,1,2,7,75,32,11,5,3,4,8,16,12,45,73,14,21,183,84,74,80,79,0]),([w5,w0,w2,w3,w1,w10,w4,w6],[6,1,19,7,8,108,3,11,5,14,10,44,77,98,2,106,27,12,92,80,85,0]),([w5,w0,w2,w3,w22,w1,w4,w6],[1,7,75,8,18,6,13,5,16,11,22,2,14,10,181,4,74,95,27,37,3,12,33,79,84,90,87,80,85,77,0]),([w0,w7,w2,w3,w1,w4,w6],[31,19,6,23,7,1,2,10,90,87,14,22,5,4,12,82,125,128,3,30,77,0]),([w0,w2,w3,w1,w4,w6,w15],[13,7,27,22,14,29,90,6,5,2,18,11,16,104,1,15,4,174,89,138,3,12,77,0]),([w5,w0,w3,w1,w4,w13,w6],[6,1,13,8,23,5,28,84,210,20,77,27,22,9,2,4,26,41,11,3,49,114,0])]
noncomputable def mtop_D10:=(BL mtop_G10x0)
set_option maxHeartbeats 0 in theorem mtop_C10x0 : K false mtop_T mtop_t 9 mtop_D9 mtop_G10x0 = true := rfl
theorem mtop_I10 : LevelNT false mtop_T 10 mtop_D10 := (LL mtop_B mtop_W mtop_I9 mtop_C10x0)
noncomputable def mtop_G11x0:=[([w5,w0,w2,w3,w1,w4,w6],[6,1,13,19,7,23,8,91,10,11,14,22,5,2,84,4,12,87,92,27,3,30,0])]
noncomputable def mtop_D11:=(BL mtop_G11x0)
set_option maxHeartbeats 0 in theorem mtop_C11x0 : K false mtop_T mtop_t 10 mtop_D10 mtop_G11x0 = true := rfl
theorem mtop_I11 : LevelNT false mtop_T 11 mtop_D11 := (LL mtop_B mtop_W mtop_I10 mtop_C11x0)
theorem mtop_L : LowN false mtop_R mtop_T 12 := lowSearchT mtop_B mtop_I11 53 (rfl)
def target (x : Fin 7 → Bool) : Bool := (340282366920938462301224944617723527168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5,6]
def graph : Sig := W stop_T
theorem sameT : mtop_T = stop_T := rfl
theorem graph_eq_T : stop_T = 340282366920938462301224944617723527168 := rfl
theorem graph_0 : bit ⟨0, by omega⟩ graph = false := by decide +kernel
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
def sample (r : Row) (i : Fin 7) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 7 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by
  rw [←theList,List.map_ofFn]
  rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r graph = target (sample r) := by unfold target; decide +kernel
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sampled]
  rfl

theorem countP_part {α : Type} (p : α → Bool) (l : List α) :
    l.countP p + l.countP (fun x => !p x) = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    cases p x <;> simp <;> omega

theorem goal_eq (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates theInputs).getD C.output zero = graph := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let r : Row := ⟨j, hj⟩
  exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)

theorem physical_true (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k theInputs.toFinset := by
  have b := baseOK_ok stop_B
  have geq := goal_eq C legal computes
  have out := get_rep (u:=true) (execute C.gates theInputs) C.output
  rw [geq] at out
  unfold Repr at out
  have ng : nrm true graph = graph := by
    change (if true && bit ⟨0, by omega⟩ graph then neg graph else graph) = graph
    rw [graph_0]
    rfl
  rw [ng] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u:=true) C.gates theInputs legal (by simp) graph_proper
    (out.resolve_right (fun h => h graph_proper))
  have ns : theInputs.all plainWord = true := b.plainR
  rw [nrm_map ns] at sub
  have eq : S = theInputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r, s, hd, iso⟩ := b.ess a (List.mem_toFinset.mp ha)
      exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩

theorem physical_false (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (h0 : ∀ g ∈ C.gates, isNot g = false)
    (computes : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = target x) :
    ∃ k, k ≤ C.gates.length ∧ Live false graph k theInputs.toFinset := by
  have b := baseOK_ok stop_B
  have geq := goal_eq C legal computes
  have out := get_rep (u:=false) (execute C.gates theInputs) C.output
  rw [geq] at out
  unfold Repr at out
  rw [nrm_false] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u:=false) C.gates theInputs legal (fun _ => h0) graph_proper
    (out.resolve_right (fun h => h graph_proper))
  have ns : theInputs.all plainWord = true := b.plainR
  rw [nrm_map ns] at sub
  have eq : S = theInputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r, s, hd, iso⟩ := b.ess a (List.mem_toFinset.mp ha)
      exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, Nat.le_trans hk List.countP_le_length, eq ▸ run⟩

theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5,6] stop_T L) :
    ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega

theorem tooSmall (h : PEqualNP.MetaComplexity.HasCircuitSize 7 target 11) : False := by
  classical
  obtain ⟨C, legal, hs, correct⟩ := h
  have hs' : C.gates.length ≤ 11 := hs
  by_cases h0 : C.gates.countP isNot = 0
  · have hnot : ∀ g ∈ C.gates, isNot g = false := by
      intro g hg
      cases hng : isNot g
      · rfl
      · have : 0 < C.gates.countP isNot := List.countP_pos_iff.mpr ⟨g, hg, hng⟩
        omega
    obtain ⟨k, hk, run⟩ := physical_false C legal hnot correct
    exact excludes (u:=false) (L:=12) mtop_L k (by omega) run
  · have hpart := countP_part isNot C.gates
    obtain ⟨k, hk, run⟩ := physical_true C legal correct
    exact excludes (u:=true) (L:=11) stop_L k (by omega) run

open PEqualNP.MetaComplexity

def tableWitness : Circuit := ⟨[⟨.and, [4, 6]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [1, 0]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [10, 4]⟩, ⟨.or, [13, 9]⟩, ⟨.and, [12, 3]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [7, 16]⟩, ⟨.or, [17, 15]⟩], 18⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 target 12 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

theorem lower (t : ℕ) (h : HasCircuitSize 7 target t) : 12 ≤ t := by
  by_contra! small
  obtain ⟨C, legal, size, eval⟩ := h
  apply tooSmall
  exact ⟨C, legal, by omega, eval⟩

end PEqualNP.Outside.V_meta_112185__k12

theorem PEqualNP.Outside.V_meta_112185__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938462301224944617723527168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938462301224944617723527168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_112185__k12.upper, PEqualNP.Outside.V_meta_112185__k12.lower⟩
