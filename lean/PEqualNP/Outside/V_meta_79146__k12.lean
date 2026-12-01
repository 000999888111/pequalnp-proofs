import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_79146__k12_aux
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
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
def bit (i : Fin 64) (a : Sig) : Bool := a.getLsbD i.val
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
abbrev Row := Fin 64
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
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 0xffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000
  | _ => 0xffffffff00000000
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
theorem W_inj {a b : Nat} (ha : a < 2^64) (hb : b < 2^64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^64 := h.1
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
  (List.range 64).all (fun r => let q := rowOf vs w r
    Nat.blt q 64 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 64).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))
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
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 64 && Nat.blt p.2 64 && T.testBit p.1 && !(T.testBit p.2)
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
  Nat.blt pm.1 64 && T.testBit pm.1 && Nat.beq pm.2 (Nat.shiftLeft 1 pm.1)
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
theorem full_testBit (n : Nat) : full.testBit n = decide (n < 64) := by
  by_cases h : n < 64
  · have : ∀ r : Fin 64, full.testBit r.val = true := by decide +kernel
    simp [h, this ⟨n, h⟩]
  · have hlt : full < 2 ^ 64 := by decide
    have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt h)))
    simp [h, this]
theorem sepStep_bit {p acc w n : Nat} {ub : Bool} (hn : n < 64)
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
theorem sepStep_le {ub : Bool} {pm acc w : Nat} (ha : acc < 2 ^ 64) : sepStep ub pm acc w < 2 ^ 64 := by
  unfold sepStep
  cases ub
  · cases Nat.beq (Nat.land w pm) 0
    · exact Nat.lt_of_le_of_lt Nat.and_le_left ha
    · exact ha
  · exact Nat.lt_of_le_of_lt Nat.and_le_left ha
theorem sepFold_lt {ub : Bool} {pm : Nat} (l : List Nat) (acc : Nat) (ha : acc < 2 ^ 64) :
    sepFold ub pm acc l < 2 ^ 64 := by
  induction l generalizing acc with
  | nil => exact ha
  | cons w l ih =>
    unfold sepFold
    cases Nat.beq acc 0
    · exact ih _ (sepStep_le ha)
    · exact Nat.two_pow_pos 64
theorem sepFold_bit {ub : Bool} {p n : Nat} (hn : n < 64) (l : List Nat) (acc : Nat)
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
theorem sepAuto_sound {u T posRows k rest a b o ka kb} (hTlt : T < 2 ^ 64)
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
  have hlt_m : sepMask u T rest a b (nb o a b) ka kb (Nat.shiftLeft 1 p) < 2 ^ 64 := by
    unfold sepMask
    have h0 : Nat.xor full T < 2 ^ 64 := Nat.xor_lt_two_pow (by decide) hTlt
    let m0 := sepStep u (Nat.shiftLeft 1 p) (Nat.xor full T) (nb o a b)
    have h1 : m0 < 2 ^ 64 := sepStep_le h0
    let m1 := bif ka then sepStep u (Nat.shiftLeft 1 p) m0 a else m0
    have h2 : m1 < 2 ^ 64 := by cases ka <;> [exact h1; exact sepStep_le h1]
    let m2 := bif kb then sepStep u (Nat.shiftLeft 1 p) m1 b else m1
    have h3 : m2 < 2 ^ 64 := by cases kb <;> [exact h2; exact sepStep_le h2]
    exact sepFold_lt rest m2 h3
  have hn64 : n < 64 := by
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
theorem sepFast_sound {u T posRows k rest a b o ka kb} (hTlt : T < 2 ^ 64)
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
        have hlt_m : m2 < 2 ^ 64 := by
          have hb0 : Nat.xor full T < 2 ^ 64 := Nat.xor_lt_two_pow (by decide) hTlt
          have hb1 : mBase < 2 ^ 64 := sepFold_lt rest _ hb0
          have hb2 : m0 < 2 ^ 64 := sepStep_le hb1
          have hb3 : m1 < 2 ^ 64 := by cases ka <;> [exact hb2; exact sepStep_le hb2]
          cases kb <;> [exact hb3; exact sepStep_le hb3]
        have hn128 : n < 64 := by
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
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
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
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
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
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^64) (q : KwD)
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
    have fw : ∀ p n, findW l p n < 2^64 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 64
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
    ∃ (hp : p < 64) (hn : n < 64), W a ∈ (l.map W).toFinset ∧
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
private lemma kwEdgeF_diff {T k m : Nat} {l : List Nat} (lt : ∀ x ∈ l, x < 2^64)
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
    have fw : ∀ p n, findW l p n < 2^64 := by
      intro p n; unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 64
      | some x => exact lt x (List.mem_of_find?_eq_some hf)
    have heq := W_inj (fw _ _) (fw _ _) hW
    rw [heq, Nat.beq_refl] at hne; exact Bool.noConfusion hne
def kwK3 (kwAt : Nat → KwD) (l : List Nat) (e0 e1 e2 : Nat) : Bool :=
  match kwEdgeF l (kwAt e0), kwEdgeF l (kwAt e1), kwEdgeF l (kwAt e2) with
  | some (a, b), some (b', c), some (c', a') =>
    Nat.beq b b' && Nat.beq c c' && Nat.beq a a'
  | _, _, _ => false
theorem kwK3_sound {T k : Nat} {kwAt : Nat → KwD} {l : List Nat}
    (nd : (l.map W).Nodup) (size : l.length = k) (lt : ∀ x ∈ l, x < 2^64)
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
    (nd : (l.map W).Nodup) (size : l.length + 1 = k) (lt : ∀ x ∈ l, x < 2^64)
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
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => (Nat.testBit x p == Nat.testBit x n) || Nat.beq x a)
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
    ∃ (hp : p < 64) (hn : n < 64), own (W a) ⟨p, hp⟩ ⟨n, hn⟩ := by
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
private lemma findWU_lt {l : List Nat} (lt : ∀ x ∈ l, x < 2^64) (p n : Nat) : findWU l p n < 2^64 := by
  unfold findWU
  cases hf : l.find? (fun x => Nat.testBit x p != Nat.testBit x n) with
  | none => exact Nat.two_pow_pos 64
  | some x => exact lt x (List.mem_of_find?_eq_some hf)
theorem kwU0_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1)
    (lt : ∀ x ∈ l, x < 2^64) (q : KwD) (hT : kwOK T q = true) (h : kwListU l q = true) :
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
    ∃ (hp : p < 64) (hn : n < 64),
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
    (lt : ∀ x ∈ l, x < 2^64)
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
    (nd : (l.map W).Nodup) (size : l.length = k) (lt : ∀ x ∈ l, x < 2^64)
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
  | 0 => 0x2222222222222222
  | 1 => 0x0c0c0c0c0c0c0c0c
  | 2 => 0x00f000f000f000f0
  | 3 => 0x0000ff000000ff00
  | _ => 0x00000000ffff0000
def loM : Nat → Nat
  | 0 => 0x4444444444444444
  | 1 => 0x3030303030303030
  | 2 => 0x0f000f000f000f00
  | 3 => 0x00ff000000ff0000
  | _ => 0x0000ffff00000000
def keM : Nat → Nat
  | 0 => 0x9999999999999999
  | 1 => 0xc3c3c3c3c3c3c3c3
  | 2 => 0xf00ff00ff00ff00f
  | 3 => 0xff0000ffff0000ff
  | _ => 0xffff00000000ffff
def shM : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.shiftLeft (Nat.land v (hiM i)) (shM i))) (Nat.shiftRight (Nat.land v (loM i)) (shM i))
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts
  decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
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
theorem permN_ok (l : List Nat) (hl : l.all (fun i => Nat.blt i 5) = true) :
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
def symOK (T : Nat) (l : List Nat) : Bool := (l.all fun i => Nat.blt i 5) && Nat.beq (permN l T) T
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
  | [x] => Nat.blt x (2^64)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^64 := by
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
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^64 := by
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
        · have l1 : p.1 < 2^64 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^64 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^64 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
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

noncomputable def swT : BTree Nat := TN (TN (TN (TN (TN (
  TL [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0x8888888888888888,0xffff0000ffff0000,0xfcfcfcfcfcfcfcfc,0xcc00cc00cc00cc]) (
  TL [0xeee0e0e0eee0e0e0,0xffffffffc0c0c0c0,0xccccccccc0c0c0c0,0xeac0eac0eac0eac0,0xeac0eac0aa00aa00,0xeecceeccaa00aa00,0xfcfca8a8fcfca8a8,0xfcfcfcfca8a8a8a8])) (TN (
  TL [0xff000000ff00,0xaeaeaeaeaeaeaeae,0xf300f300f300f300,0xf0c0f0c0f0c0f0c,0xffff00ccffff00cc,0xff003300ff003300,0xbbaabbaabbaabbaa,0xff00f000ff00f000]) (
  TL [0xfcfcccccf0f00000,0xc8c8c8c888888888,0xffccccccff000000,0xcc888888cc888888,0xccc0c0c0ccc0c0c0,0xccc0ccc0c0c0c0c0,0xfcfcfcfcfcfcf0f0,0x8888888800000000]))) (TN (TN (
  TL [0xffffccccffffcccc,0xeeaaffaaeeaaffaa,0x3333000033330000,0xffccccccffcccccc,0xcccccc00cccccc,0x3333330033333300,0xf8f8f8f8f8f8f8f8,0xffff8888ffff8888]) (
  TL [0xececa0a0ececa0a0,0xececececa0a0a0a0,0xff888888ff888888,0xfff0f0f0fff0f0f0,0xff88ff8888888888,0xf0f0f0f0f0f00000,0xf000f000f000f000,0xfefefefe00000000])) (
  TL [0xc4c4c4c4c4c4c4c4,0x8c8c8c8c8c8c8c8c,0xf0f0f0f000000000,0x44444444cccccccc,0x88888888cccccccc,0xc0c0c0ccccccccc,0xc0c0c0c0cccccccc,0xeaeaeaeaaaaaaaaa]))) (TN (TN (TN (
  TL [0x5050505050505050,0xffffaa00ffffaa00,0xc0c0c0c0c0c0c0c,0xff00aa00ff00aa00,0xffaa0000ffaa0000,0xeeaaeeaaeeaaeeaa,0xffffaaaaffffaaaa,0xffaaffaaffaaffaa]) (
  TL [0xea00ea00aa00aa00,0xaaaaaaaa80808080,0xfcfcfcfcc0c0c0c0,0xeeeeaaaaeeeeaaaa,0xffffffffff000000,0xffaaffaaaaaaaaaa,0xaaaaaaaaaaaa0000,0xff00ff00ff000000])) (
  TL [0xeaeaeaeac0c0c0c0,0xffffffff00000000,0xeaeaeaea00000000,0xe0e0e0eeeeeeeee,0xaaaaaaaa00000000,0xaeaeaeae0c0c0c0c,0x5555555500000000,0xeaeaeaeaeaeaeaea])) (TN (TN (
  TL [0xeecceecceecceecc,0x4444cccc4444cccc,0xfaf0faf0faf0faf0,0x5500ff005500ff00,0xaa00aa00aa00aa00,0x3322332233223322,0xf000f000f000f00,0xffaa0000ffaa]) (
  TL [0xfcfcf8f8fcfcf8f8,0xcccccccc88888888,0xeeaaeeaacc00cc00,0xfcccfcccfcccfccc,0xeeeeaaaacccc0000,0xfcfcccccfcfccccc,0xfcfcfcfcf8f8f8f8,0xffffffffcccccccc])) (
  TL [0xffc0c0c0ffc0c0c0,0xfcfcfcfcfcfc0000,0xa8a8a8a8a8a8a8a8,0xfcfcfcfc00000000,0xeeeeeeeecccccccc,0xfafafafaf0f0f0f0,0xffffaaaaffff0000,0xffffffffaaaaaaaa])))) (TN (TN (TN (TN (
  TL [0x3300330033003300,0xfafafafafafafafa,0xffaaaaaaffaaaaaa,0xeeeeeeeeeeeeeeee,0xff000000ff000000,0xcc00ff00cc00ff00,0xfa00fa00fa00fa00,0x3300ff003300ff00]) (
  TL [0xffff8080ffff8080,0xffffffff80808080,0xe8e8e8e8e8e8e8e8,0xea00ea00ea00ea00,0xeaaaeaaaeaaaeaaa,0xffffc0c0ffffc0c0,0xeaeaaaaaeaeaaaaa,0xffffffffc0c00000])) (TN (
  TL [0xafaaafaaafaaafaa,0xf000ff00f000ff00,0xccccffccccccffcc,0xa0a0a0a0a0a0a0a,0xcccc0000cccc,0xfff0fff0fff0fff0,0xa0a0a0a0a0a0a0a0,0xc0c0c0c0c0c0c0c0]) (
  TL [0xffffffff88888888,0xf0f00000f0f00000,0xfefefefefefefefe,0xeeeecccceeeecccc,0xaaaa8888aaaa8888,0xccccc0c0ccccc0c0,0xfcfcfcfccccccccc,0xffccffcccccccccc]))) (TN (TN (
  TL [0x7700770077007700,0xee00ee00ee00ee00,0x1100110011001100,0xf2f2f2f2f2f2f2f2,0x2222222222222222,0xbb00bb00bb00bb00,0x4444444444444444,0xcc00cc00cc00cc00]) (
  TL [0xfffffffff0f0f0f0,0xfefefefef0f0f0f0,0xaaaaaaaa88888888,0xeeeeeeeee0e0e0e0,0xfff0fff0f0f0f0f0,0xeeeeeeeeeeee0000,0xaaaa0000aaaa0000,0xcccc8888cccc8888])) (
  TL [0xffffc0c0ffff0000,0xeeeeeeeeaaaaaaaa,0xffffeaeaffff0000,0xfefeaaaafefeaaaa,0xfefefefeaaaaaaaa,0xffeaeaeaffc0c0c0,0xffffffffffff0000,0xffaaaaaaff000000]))) (TN (TN (TN (
  TL [0xffcceeccffcceecc,0x44cccc0044cccc,0xaaaa0000aaaa,0xfcfc0000fcfc0000,0xfeaafeaafeaafeaa,0xffffff00ffffff00,0xbbaaffaabbaaffaa,0xffccffccffccffcc]) (
  TL [0x8080808080808080,0xffffffffa0a0a0a0,0xf8f8f8f8f0f0f0f0,0xe0e0e0e0e0e0e0e0,0xfcf0fcf0fcf0fcf0,0xfcfcf0f0fcfcf0f0,0xf0f0f0f0c0c0c0c0,0xeca0eca0eca0eca0])) (
  TL [0x2a2a2a2a2a2a2a2a,0x3f003f003f003f00,0x3c3c3c3c3c3c3c3c,0x4c4c4c4c4c4c4c4c,0xc8c8c8c8c8c8c8c8,0xeeeeeeee00000000,0xcccccccc00000000,0xf0f0f0f00000000])) (TN (TN (
  TL [0xcccceeeecccceeee,0xf0f0fafaf0f0fafa,0x5500000055000000,0x5500550055005500,0xcccc0000cccc0000,0x5555000055550000,0x5454545454545454,0xfc00fc00fc00fc00]) (
  TL [0xc000c000c000c000,0xc0c00000c0c00000,0xff00ff0000000000,0xffff000000000000,0xfcfcfcfcf0f0f0f0,0xfaaafaaafaaafaaa,0xc8c88888c8c88888,0xfafaaaaafafaaaaa])) (
  TL [0xffc0ffc0ffc0ffc0,0xc0c0c0c000000000,0xcccccccccccc0000,0xfca8a8a8fca8a8a8,0xecececececececec,0xececececececa0a0,0xfafafafa00000000,0xc8c8c8c8c0c0c0c0]))))
noncomputable def swAt (i : Nat) : Nat := swT.get 0 i

def s10_T : Nat := 0xe8e8e8e8e8e8e8e8
def s10_R : List Nat := [0, 1, 2]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s10_Y : ∀ i < 0, SliceN true s10_R s10_T (s10_zAt i) := by omega
noncomputable def s10_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s10_cutAt (i : Nat) : CutV := mkCutF true s10_zAt (s10_cAt i)
noncomputable def s10_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s10_kcAt (_ : Nat) : List Nat := []
def s10_permAt (_ : Nat) : List Nat := []
noncomputable def s10_t : FTabs := ⟨0, s10_cutAt, [(3,8),(5,32),(6,64)], 0, s10_kwAt, 0, s10_kcAt, 0, s10_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s10_W : FTabsP true s10_R s10_T s10_t :=
  ⟨cutsGoodF s10_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s10_T (s10_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s10_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s10_T (s10_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s10_st2 (_ : Nat) : List Nat := []
theorem s10_I2 : LevelNF true s10_T 2 0 s10_st2 := by intro j hj; omega
noncomputable def s10_stT3 : BTree (Nat × Nat) := 
  TL [(50339841,0)]
noncomputable def s10_st3 (i : Nat) : List Nat := getW swAt (s10_stT3.get (0,0) i)
noncomputable def s10_hT3 : BTree (List Nat) := 
  TL [[]]
noncomputable def s10_h3 (i : Nat) : List Nat := s10_hT3.get [] i
noncomputable def s10_chk3 (j : Nat) : Bool := stOKF true s10_T s10_t 2 0 s10_st2 (s10_st3 j) (s10_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s10_C3 : sp s10_chk3 1 0 := span_ok (by decide +kernel)
theorem s10_I3 : LevelNF true s10_T 3 1 s10_st3 := levelStepF s10_B s10_W s10_I2 s10_C3
theorem s10_L : LowN true s10_R s10_T 4 := lowSearchF s10_B s10_I3 (by omega) (by decide +kernel)

def s9_T : Nat := 0xe8a8e8a8e8a8e8a8
def s9_R : List Nat := [0, 1, 2, 3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
theorem s9_S0 : SliceN true s9_R s9_T (0xff00ff00ff00ff00,4,[0, 1, 2]) := mkSlice (w:=8) s9_B s10_B s10_L (by decide +kernel)
def s9_zAt : Nat → SliceD
  | 0 => (0xff00ff00ff00ff00,4,[0,1,2])
  | _ => (0,0,[])
theorem s9_Y : ∀ i < 1, SliceN true s9_R s9_T (s9_zAt i) := by
  intro i hi; interval_cases i
  · exact s9_S0
noncomputable def s9_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s9_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s9_cT.get (0,[]) i
noncomputable def s9_cutAt (i : Nat) : CutV := mkCutF true s9_zAt (s9_cAt i)
noncomputable def s9_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s9_kcAt (_ : Nat) : List Nat := []
def s9_permAt (_ : Nat) : List Nat := []
noncomputable def s9_t : FTabs := ⟨1, s9_cutAt, [(3,8),(5,32),(14,16384),(11,2048),(13,8192)], 0, s9_kwAt, 0, s9_kcAt, 0, s9_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s9_W : FTabsP true s9_R s9_T s9_t :=
  ⟨cutsGoodF s9_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s9_T (s9_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s9_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s9_T (s9_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s9_st3 (_ : Nat) : List Nat := []
theorem s9_I3 : LevelNF true s9_T 3 0 s9_st3 := by intro j hj; omega
noncomputable def s9_stT4 : BTree (Nat × Nat) := 
  TL [(0x4003002001,0)]
noncomputable def s9_st4 (i : Nat) : List Nat := getW swAt (s9_stT4.get (0,0) i)
noncomputable def s9_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s9_h4 (i : Nat) : List Nat := s9_hT4.get [] i
noncomputable def s9_chk4 (j : Nat) : Bool := stOKF true s9_T s9_t 3 0 s9_st3 (s9_st4 j) (s9_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s9_C4 : sp s9_chk4 1 0 := span_ok (by decide +kernel)
theorem s9_I4 : LevelNF true s9_T 4 1 s9_st4 := levelStepF s9_B s9_W s9_I3 s9_C4
theorem s9_L : LowN true s9_R s9_T 5 := lowSearchF s9_B s9_I4 (by omega) (by decide +kernel)

def s11_T : Nat := 0xa880a880a880a880
def s11_R : List Nat := [0, 1, 2, 3]
def s11_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
theorem s11_S0 : SliceN true s11_R s11_T (0xaaaaaaaaaaaaaaaa,4,[1, 2, 3]) := mkSlice (w:=1) s11_B s10_B s10_L (by decide +kernel)
def s11_zAt : Nat → SliceD
  | 0 => (0xaaaaaaaaaaaaaaaa,4,[1,2,3])
  | _ => (0,0,[])
theorem s11_Y : ∀ i < 1, SliceN true s11_R s11_T (s11_zAt i) := by
  intro i hi; interval_cases i
  · exact s11_S0
noncomputable def s11_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s11_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s11_cT.get (0,[]) i
noncomputable def s11_cutAt (i : Nat) : CutV := mkCutF true s11_zAt (s11_cAt i)
noncomputable def s11_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s11_kcAt (_ : Nat) : List Nat := []
def s11_permAt (_ : Nat) : List Nat := []
noncomputable def s11_t : FTabs := ⟨1, s11_cutAt, [(7,128),(11,2048),(13,8192)], 0, s11_kwAt, 0, s11_kcAt, 0, s11_permAt⟩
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
  TL [(0x4003002001,0)]
noncomputable def s11_st4 (i : Nat) : List Nat := getW swAt (s11_stT4.get (0,0) i)
noncomputable def s11_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s11_h4 (i : Nat) : List Nat := s11_hT4.get [] i
noncomputable def s11_chk4 (j : Nat) : Bool := stOKF true s11_T s11_t 3 0 s11_st3 (s11_st4 j) (s11_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s11_C4 : sp s11_chk4 1 0 := span_ok (by decide +kernel)
theorem s11_I4 : LevelNF true s11_T 4 1 s11_st4 := levelStepF s11_B s11_W s11_I3 s11_C4
theorem s11_L : LowN true s11_R s11_T 5 := lowSearchF s11_B s11_I4 (by omega) (by decide +kernel)

def s12_T : Nat := 0xe888e888e888e888
def s12_R : List Nat := [0, 1, 2, 3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
theorem s12_S0 : SliceN true s12_R s12_T (0xf0f0f0f0f0f0f0f0,4,[0, 1, 3]) := mkSlice (w:=4) s12_B s10_B s10_L (by decide +kernel)
def s12_zAt : Nat → SliceD
  | 0 => (0xf0f0f0f0f0f0f0f0,4,[0,1,3])
  | _ => (0,0,[])
theorem s12_Y : ∀ i < 1, SliceN true s12_R s12_T (s12_zAt i) := by
  intro i hi; interval_cases i
  · exact s12_S0
noncomputable def s12_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s12_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s12_cT.get (0,[]) i
noncomputable def s12_cutAt (i : Nat) : CutV := mkCutF true s12_zAt (s12_cAt i)
noncomputable def s12_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s12_kcAt (_ : Nat) : List Nat := []
def s12_permAt (_ : Nat) : List Nat := []
noncomputable def s12_t : FTabs := ⟨1, s12_cutAt, [(3,8),(13,8192),(14,16384),(7,128),(11,2048)], 0, s12_kwAt, 0, s12_kcAt, 0, s12_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s12_W : FTabsP true s12_R s12_T s12_t :=
  ⟨cutsGoodF s12_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s12_T (s12_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s12_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s12_T (s12_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s12_st3 (_ : Nat) : List Nat := []
theorem s12_I3 : LevelNF true s12_T 3 0 s12_st3 := by intro j hj; omega
noncomputable def s12_stT4 : BTree (Nat × Nat) := 
  TL [(0x4003002001,0)]
noncomputable def s12_st4 (i : Nat) : List Nat := getW swAt (s12_stT4.get (0,0) i)
noncomputable def s12_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s12_h4 (i : Nat) : List Nat := s12_hT4.get [] i
noncomputable def s12_chk4 (j : Nat) : Bool := stOKF true s12_T s12_t 3 0 s12_st3 (s12_st4 j) (s12_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s12_C4 : sp s12_chk4 1 0 := span_ok (by decide +kernel)
theorem s12_I4 : LevelNF true s12_T 4 1 s12_st4 := levelStepF s12_B s12_W s12_I3 s12_C4
theorem s12_L : LowN true s12_R s12_T 5 := lowSearchF s12_B s12_I4 (by omega) (by decide +kernel)

def s2_T : Nat := 0xeac8eac8eac8eac8
def s2_R : List Nat := [0, 1, 2, 3]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s2_Y : ∀ i < 0, SliceN true s2_R s2_T (s2_zAt i) := by omega
noncomputable def s2_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s2_cutAt (i : Nat) : CutV := mkCutF true s2_zAt (s2_cAt i)
noncomputable def s2_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s2_kcAt (_ : Nat) : List Nat := []
def s2_permAt (_ : Nat) : List Nat := []
noncomputable def s2_t : FTabs := ⟨0, s2_cutAt, [(3,8),(6,64),(9,512)], 0, s2_kwAt, 0, s2_kcAt, 0, s2_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s2_W : FTabsP true s2_R s2_T s2_t :=
  ⟨cutsGoodF s2_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s2_T (s2_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s2_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s2_T (s2_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s2_st2 (_ : Nat) : List Nat := []
theorem s2_I2 : LevelNF true s2_T 2 0 s2_st2 := by intro j hj; omega
noncomputable def s2_stT3 : BTree (Nat × Nat) := 
  TL [(0x4003002001,0)]
noncomputable def s2_st3 (i : Nat) : List Nat := getW swAt (s2_stT3.get (0,0) i)
noncomputable def s2_hT3 : BTree (List Nat) := 
  TL [[]]
noncomputable def s2_h3 (i : Nat) : List Nat := s2_hT3.get [] i
noncomputable def s2_chk3 (j : Nat) : Bool := stOKF true s2_T s2_t 2 0 s2_st2 (s2_st3 j) (s2_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s2_C3 : sp s2_chk3 1 0 := span_ok (by decide +kernel)
theorem s2_I3 : LevelNF true s2_T 3 1 s2_st3 := levelStepF s2_B s2_W s2_I2 s2_C3
theorem s2_L : LowN true s2_R s2_T 4 := lowSearchF s2_B s2_I3 (by omega) (by decide +kernel)

def s1_T : Nat := 0xe888e080e888e080
def s1_R : List Nat := [0, 1, 2, 3, 4]
def s1_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,5,13),(4,3,19)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
theorem s1_S0 : SliceN true s1_R s1_T (0xff00ff00ff00ff00,5,[2, 0, 1, 4]) := mkSlice (w:=8) s1_B s9_B s9_L (by decide +kernel)
theorem s1_S1 : SliceN true s1_R s1_T (0xffff0000ffff,5,[2, 0, 1, 3]) := mkSlice (w:=0) s1_B s11_B s11_L (by decide +kernel)
theorem s1_S2 : SliceN true s1_R s1_T (0xffff0000ffff0000,5,[0, 1, 2, 3]) := mkSlice (w:=16) s1_B s12_B s12_L (by decide +kernel)
theorem s1_S3 : SliceN true s1_R s1_T (0xaaaaaaaaaaaaaaaa,4,[1, 2, 3, 4]) := mkSlice (w:=1) s1_B s2_B s2_L (by decide +kernel)
theorem s1_S4 : SliceN true s1_R s1_T (0xcccccccccccccccc,4,[0, 2, 3, 4]) := mkSlice (w:=2) s1_B s2_B s2_L (by decide +kernel)
theorem s1_S5 : SliceN true s1_R s1_T (0xf0f00000f0f0,4,[0, 1, 3]) := mkSlice (w:=4) s1_B s10_B s10_L (by decide +kernel)
def s1_zAt : Nat → SliceD
  | 0 => (0xff00ff00ff00ff00,5,[2,0,1,4])
  | 1 => (0xffff0000ffff,5,[2,0,1,3])
  | 2 => (0xffff0000ffff0000,5,[0,1,2,3])
  | 3 => (0xaaaaaaaaaaaaaaaa,4,[1,2,3,4])
  | 4 => (0xcccccccccccccccc,4,[0,2,3,4])
  | 5 => (0xf0f00000f0f0,4,[0,1,3])
  | _ => (0,0,[])
theorem s1_Y : ∀ i < 6, SliceN true s1_R s1_T (s1_zAt i) := by
  intro i hi; interval_cases i
  · exact s1_S0
  · exact s1_S1
  · exact s1_S2
  · exact s1_S3
  · exact s1_S4
  · exact s1_S5
noncomputable def s1_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
noncomputable def s1_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s1_cT.get (0,[]) i
noncomputable def s1_cutAt (i : Nat) : CutV := mkCutF true s1_zAt (s1_cAt i)
noncomputable def s1_kwT : BTree KwD := 
  TL [(7,12,6,13,5,14)]
noncomputable def s1_kwAt (i : Nat) : KwD := s1_kwT.get (0,0,0,0,0,0) i
noncomputable def s1_kcAt (_ : Nat) : List Nat := []
def s1_permAt : Nat → List Nat
  | 0 => []
  | _ => []
noncomputable def s1_t : FTabs := ⟨6, s1_cutAt, [(7,128),(13,8192),(19,524288),(14,16384),(29,0x20000000),(27,0x8000000),(30,0x40000000)], 1, s1_kwAt, 0, s1_kcAt, 1, s1_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s1_W : FTabsP true s1_R s1_T s1_t :=
  ⟨cutsGoodF s1_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s1_T (s1_kwAt j)) 1 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s1_kcAt j).all (fun e => Nat.blt e 1)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s1_T (s1_permAt j)) 1 0 = true) i (Nat.zero_le i) hi⟩
def s1_st4 (_ : Nat) : List Nat := []
theorem s1_I4 : LevelNF true s1_T 4 0 s1_st4 := by intro j hj; omega
noncomputable def s1_stT5 : BTree (Nat × Nat) := 
  TL [(0x4003002001005,6)]
noncomputable def s1_st5 (i : Nat) : List Nat := getW swAt (s1_stT5.get (0,0) i)
noncomputable def s1_hT5 : BTree (List Nat) := 
  TL [[0x4003002001,4099075]]
noncomputable def s1_h5 (i : Nat) : List Nat := s1_hT5.get [] i
noncomputable def s1_chk5 (j : Nat) : Bool := stOKF true s1_T s1_t 4 0 s1_st4 (s1_st5 j) (s1_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s1_C5 : sp s1_chk5 1 0 := span_ok (by decide +kernel)
theorem s1_I5 : LevelNF true s1_T 5 1 s1_st5 := levelStepF s1_B s1_W s1_I4 s1_C5
noncomputable def s1_stT6 : BTree (Nat × Nat) := 
  TL [(0x6004003002001,0)]
noncomputable def s1_st6 (i : Nat) : List Nat := getW swAt (s1_stT6.get (0,0) i)
noncomputable def s1_hT6 : BTree (List Nat) := 
  TL [[0x1004003002006001,5,61442112]]
noncomputable def s1_h6 (i : Nat) : List Nat := s1_hT6.get [] i
noncomputable def s1_chk6 (j : Nat) : Bool := stOKF true s1_T s1_t 5 1 s1_st5 (s1_st6 j) (s1_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s1_C6 : sp s1_chk6 1 0 := span_ok (by decide +kernel)
theorem s1_I6 : LevelNF true s1_T 6 1 s1_st6 := levelStepF s1_B s1_W s1_I5 s1_C6
theorem s1_L : LowN true s1_R s1_T 7 := lowSearchF s1_B s1_I6 (by omega) (by decide +kernel)

def s18_T : Nat := 0xfeeafeeafeeafeea
def s18_R : List Nat := [0, 1, 2, 3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
theorem s18_S0 : SliceN true s18_R s18_T (0x5555555555555555,4,[1, 2, 3]) := mkSlice (w:=0) s18_B s10_B s10_L (by decide +kernel)
def s18_zAt : Nat → SliceD
  | 0 => (0x5555555555555555,4,[1,2,3])
  | _ => (0,0,[])
theorem s18_Y : ∀ i < 1, SliceN true s18_R s18_T (s18_zAt i) := by
  intro i hi; interval_cases i
  · exact s18_S0
noncomputable def s18_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s18_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s18_cT.get (0,[]) i
noncomputable def s18_cutAt (i : Nat) : CutV := mkCutF true s18_zAt (s18_cAt i)
noncomputable def s18_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s18_kcAt (_ : Nat) : List Nat := []
def s18_permAt (_ : Nat) : List Nat := []
noncomputable def s18_t : FTabs := ⟨1, s18_cutAt, [(6,64),(1,2),(10,1024),(12,4096),(3,8),(5,32),(9,512)], 0, s18_kwAt, 0, s18_kcAt, 0, s18_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s18_W : FTabsP true s18_R s18_T s18_t :=
  ⟨cutsGoodF s18_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s18_T (s18_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s18_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s18_T (s18_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s18_st3 (_ : Nat) : List Nat := []
theorem s18_I3 : LevelNF true s18_T 3 0 s18_st3 := by intro j hj; omega
noncomputable def s18_stT4 : BTree (Nat × Nat) := 
  TL [(0x4003002001,0)]
noncomputable def s18_st4 (i : Nat) : List Nat := getW swAt (s18_stT4.get (0,0) i)
noncomputable def s18_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s18_h4 (i : Nat) : List Nat := s18_hT4.get [] i
noncomputable def s18_chk4 (j : Nat) : Bool := stOKF true s18_T s18_t 3 0 s18_st3 (s18_st4 j) (s18_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s18_C4 : sp s18_chk4 1 0 := span_ok (by decide +kernel)
theorem s18_I4 : LevelNF true s18_T 4 1 s18_st4 := levelStepF s18_B s18_W s18_I3 s18_C4
theorem s18_L : LowN true s18_R s18_T 5 := lowSearchF s18_B s18_I4 (by omega) (by decide +kernel)

def s13_T : Nat := 0xfeeafcc8feeafcc8
def s13_R : List Nat := [0, 1, 2, 3, 4]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,2,10),(4,1,17)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
theorem s13_S0 : SliceN true s13_R s13_T (0x555500005555,4,[1, 2, 3]) := mkSlice (w:=0) s13_B s10_B s10_L (by decide +kernel)
theorem s13_S1 : SliceN true s13_R s13_T (0xf0f0f0f0f0f0f0f,4,[0, 1, 3, 4]) := mkSlice (w:=0) s13_B s2_B s2_L (by decide +kernel)
theorem s13_S2 : SliceN true s13_R s13_T (0xff00ff00ff00ff,4,[0, 1, 2, 4]) := mkSlice (w:=0) s13_B s2_B s2_L (by decide +kernel)
theorem s13_S3 : SliceN true s13_R s13_T (0xffff0000ffff0000,5,[0, 1, 2, 3]) := mkSlice (w:=16) s13_B s18_B s18_L (by decide +kernel)
def s13_zAt : Nat → SliceD
  | 0 => (0x555500005555,4,[1,2,3])
  | 1 => (0xf0f0f0f0f0f0f0f,4,[0,1,3,4])
  | 2 => (0xff00ff00ff00ff,4,[0,1,2,4])
  | 3 => (0xffff0000ffff0000,5,[0,1,2,3])
  | _ => (0,0,[])
theorem s13_Y : ∀ i < 4, SliceN true s13_R s13_T (s13_zAt i) := by
  intro i hi; interval_cases i
  · exact s13_S0
  · exact s13_S1
  · exact s13_S2
  · exact s13_S3
noncomputable def s13_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[]),(1,[]),(2,[]),(3,[])]
noncomputable def s13_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s13_cT.get (0,[]) i
noncomputable def s13_cutAt (i : Nat) : CutV := mkCutF true s13_zAt (s13_cAt i)
noncomputable def s13_kwT : BTree KwD := 
  TL [(6,0,4,10,2,12),(3,20,2,21,1,22)]
noncomputable def s13_kwAt (i : Nat) : KwD := s13_kwT.get (0,0,0,0,0,0) i
noncomputable def s13_kcAt (_ : Nat) : List Nat := []
def s13_permAt : Nat → List Nat
  | 0 => []
  | 1 => [2]
  | _ => []
noncomputable def s13_t : FTabs := ⟨4, s13_cutAt, [(3,8),(6,64),(10,1024),(17,131072),(12,4096),(21,2097152),(13,8192),(22,4194304),(25,33554432),(26,67108864),(7,128),(11,2048)], 2, s13_kwAt, 0, s13_kcAt, 2, s13_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s13_W : FTabsP true s13_R s13_T s13_t :=
  ⟨cutsGoodF s13_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s13_T (s13_kwAt j)) 2 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s13_kcAt j).all (fun e => Nat.blt e 2)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s13_T (s13_permAt j)) 2 0 = true) i (Nat.zero_le i) hi⟩
def s13_st4 (_ : Nat) : List Nat := []
theorem s13_I4 : LevelNF true s13_T 4 0 s13_st4 := by intro j hj; omega
noncomputable def s13_stT5 : BTree (Nat × Nat) := 
  TL [(0x4007003002001,6),(0x4003002001008,6)]
noncomputable def s13_st5 (i : Nat) : List Nat := getW swAt (s13_stT5.get (0,0) i)
noncomputable def s13_hT5 : BTree (List Nat) := 
  TL [[3,4098828],[4100]]
noncomputable def s13_h5 (i : Nat) : List Nat := s13_hT5.get [] i
noncomputable def s13_chk5 (j : Nat) : Bool := stOKF true s13_T s13_t 4 0 s13_st4 (s13_st5 j) (s13_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s13_C5 : sp s13_chk5 2 0 := span_ok (by decide +kernel)
theorem s13_I5 : LevelNF true s13_T 5 2 s13_st5 := levelStepF s13_B s13_W s13_I4 s13_C5
noncomputable def s13_stT6 : BTree (Nat × Nat) := 
  TL [(0x6004003002001,0)]
noncomputable def s13_st6 (i : Nat) : List Nat := getW swAt (s13_stT6.get (0,0) i)
noncomputable def s13_hT6 : BTree (List Nat) := 
  TL [[0x4003002001,0xea689103a98944,0xea669143a99145,4100103]]
noncomputable def s13_h6 (i : Nat) : List Nat := s13_hT6.get [] i
noncomputable def s13_chk6 (j : Nat) : Bool := stOKF true s13_T s13_t 5 2 s13_st5 (s13_st6 j) (s13_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s13_C6 : sp s13_chk6 1 0 := span_ok (by decide +kernel)
theorem s13_I6 : LevelNF true s13_T 6 1 s13_st6 := levelStepF s13_B s13_W s13_I5 s13_C6
theorem s13_L : LowN true s13_R s13_T 7 := lowSearchF s13_B s13_I6 (by omega) (by decide +kernel)

def s19_T : Nat := 0xe8a8c800e8a8c800
def s19_R : List Nat := [0, 1, 2, 3, 4]
def s19_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,10,14),(3,3,11),(4,3,19)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
theorem s19_S0 : SliceN true s19_R s19_T (0xff00ff00ff00ff00,5,[1, 0, 2, 4]) := mkSlice (w:=8) s19_B s9_B s9_L (by decide +kernel)
def s19_zAt : Nat → SliceD
  | 0 => (0xff00ff00ff00ff00,5,[1,0,2,4])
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
noncomputable def s19_t : FTabs := ⟨1, s19_cutAt, [(11,2048),(14,16384),(19,524288),(21,2097152),(29,0x20000000),(30,0x40000000)], 0, s19_kwAt, 0, s19_kcAt, 0, s19_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s19_W : FTabsP true s19_R s19_T s19_t :=
  ⟨cutsGoodF s19_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s19_T (s19_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s19_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s19_T (s19_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s19_st4 (_ : Nat) : List Nat := []
theorem s19_I4 : LevelNF true s19_T 4 0 s19_st4 := by intro j hj; omega
noncomputable def s19_stT5 : BTree (Nat × Nat) := 
  TL [(0x6004003002001,0)]
noncomputable def s19_st5 (i : Nat) : List Nat := getW swAt (s19_stT5.get (0,0) i)
noncomputable def s19_hT5 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s19_h5 (i : Nat) : List Nat := s19_hT5.get [] i
noncomputable def s19_chk5 (j : Nat) : Bool := stOKF true s19_T s19_t 4 0 s19_st4 (s19_st5 j) (s19_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s19_C5 : sp s19_chk5 1 0 := span_ok (by decide +kernel)
theorem s19_I5 : LevelNF true s19_T 5 1 s19_st5 := levelStepF s19_B s19_W s19_I4 s19_C5
theorem s19_L : LowN true s19_R s19_T 6 := lowSearchF s19_B s19_I5 (by omega) (by decide +kernel)

def s23_T : Nat := 0xeaa8eaa8eaa8eaa8
def s23_R : List Nat := [0, 1, 2, 3]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
def s23_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s23_Y : ∀ i < 0, SliceN true s23_R s23_T (s23_zAt i) := by omega
noncomputable def s23_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s23_cutAt (i : Nat) : CutV := mkCutF true s23_zAt (s23_cAt i)
noncomputable def s23_kwT : BTree KwD := 
  TL [(14,1,10,5,6,9),(14,1,12,3,6,9),(14,1,12,3,10,5),(9,6,8,7,1,14),(5,10,4,11,1,14),(3,12,2,13,1,14)]
noncomputable def s23_kwAt (i : Nat) : KwD := s23_kwT.get (0,0,0,0,0,0) i
noncomputable def s23_kcAt (_ : Nat) : List Nat := []
def s23_permAt (_ : Nat) : List Nat := []
noncomputable def s23_t : FTabs := ⟨0, s23_cutAt, [(3,8),(14,16384),(5,32),(9,512)], 6, s23_kwAt, 0, s23_kcAt, 0, s23_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s23_W : FTabsP true s23_R s23_T s23_t :=
  ⟨cutsGoodF s23_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s23_T (s23_kwAt j)) 6 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s23_kcAt j).all (fun e => Nat.blt e 6)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s23_T (s23_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s23_st4 (_ : Nat) : List Nat := []
theorem s23_I4 : LevelNF true s23_T 4 0 s23_st4 := by intro j hj; omega
noncomputable def s23_stT5 : BTree (Nat × Nat) := 
  TL [(0x4003002001,0)]
noncomputable def s23_st5 (i : Nat) : List Nat := getW swAt (s23_stT5.get (0,0) i)
noncomputable def s23_hT5 : BTree (List Nat) := 
  TL [[0,0xfa400403e8800,0xfa800c03e9802,0xfac01403ea804]]
noncomputable def s23_h5 (i : Nat) : List Nat := s23_hT5.get [] i
noncomputable def s23_chk5 (j : Nat) : Bool := stOKF true s23_T s23_t 4 0 s23_st4 (s23_st5 j) (s23_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s23_C5 : sp s23_chk5 1 0 := span_ok (by decide +kernel)
theorem s23_I5 : LevelNF true s23_T 5 1 s23_st5 := levelStepF s23_B s23_W s23_I4 s23_C5
theorem s23_L : LowN true s23_R s23_T 6 := lowSearchF s23_B s23_I5 (by omega) (by decide +kernel)

def s22_T : Nat := 0xfeeaeac8feeaeac8
def s22_R : List Nat := [0, 1, 2, 3, 4]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,1,17)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
theorem s22_S0 : SliceN true s22_R s22_T (0x5555555555555555,5,[1, 2, 3, 4]) := mkSlice (w:=0) s22_B s12_B s12_L (by decide +kernel)
theorem s22_S1 : SliceN true s22_R s22_T (0x3333333333333333,5,[0, 3, 4, 2]) := mkSlice (w:=0) s22_B s9_B s9_L (by decide +kernel)
theorem s22_S2 : SliceN true s22_R s22_T (0xf0f0f0f0f0f0f0f0,5,[1, 0, 3, 4]) := mkSlice (w:=4) s22_B s18_B s18_L (by decide +kernel)
theorem s22_S3 : SliceN true s22_R s22_T (0x5500550055005500,4,[1, 2, 4]) := mkSlice (w:=8) s22_B s10_B s10_L (by decide +kernel)
theorem s22_S4 : SliceN true s22_R s22_T (0xf0f0f0f0f0f0f0f,6,[0, 1, 3, 4]) := mkSlice (w:=0) s22_B s23_B s23_L (by decide +kernel)
theorem s22_S5 : SliceN true s22_R s22_T (0xffff0000ffff0000,5,[0, 1, 2, 3]) := mkSlice (w:=16) s22_B s18_B s18_L (by decide +kernel)
theorem s22_S6 : SliceN true s22_R s22_T (0x3030303030303030,4,[0, 3, 4]) := mkSlice (w:=4) s22_B s10_B s10_L (by decide +kernel)
theorem s22_S7 : SliceN true s22_R s22_T (0x5555000055550000,4,[1, 2, 3]) := mkSlice (w:=16) s22_B s10_B s10_L (by decide +kernel)
theorem s22_S8 : SliceN true s22_R s22_T (0xff00ff00ff00ff,4,[0, 1, 2, 4]) := mkSlice (w:=0) s22_B s2_B s2_L (by decide +kernel)
theorem s22_S9 : SliceN true s22_R s22_T (0xffff0000ffff,4,[0, 1, 2, 3]) := mkSlice (w:=0) s22_B s2_B s2_L (by decide +kernel)
def s22_zAt : Nat → SliceD
  | 0 => (0x5555555555555555,5,[1,2,3,4])
  | 1 => (0x3333333333333333,5,[0,3,4,2])
  | 2 => (0xf0f0f0f0f0f0f0f0,5,[1,0,3,4])
  | 3 => (0x5500550055005500,4,[1,2,4])
  | 4 => (0xf0f0f0f0f0f0f0f,6,[0,1,3,4])
  | 5 => (0xffff0000ffff0000,5,[0,1,2,3])
  | 6 => (0x3030303030303030,4,[0,3,4])
  | 7 => (0x5555000055550000,4,[1,2,3])
  | 8 => (0xff00ff00ff00ff,4,[0,1,2,4])
  | 9 => (0xffff0000ffff,4,[0,1,2,3])
  | _ => (0,0,[])
theorem s22_Y : ∀ i < 10, SliceN true s22_R s22_T (s22_zAt i) := by
  intro i hi; interval_cases i
  · exact s22_S0
  · exact s22_S1
  · exact s22_S2
  · exact s22_S3
  · exact s22_S4
  · exact s22_S5
  · exact s22_S6
  · exact s22_S7
  · exact s22_S8
  · exact s22_S9
noncomputable def s22_cT : BTree (Nat × List (Nat × Nat × Nat)) := TN (TN (
  TL [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]) (
  TL [(4,[(0,0,3),(3,4,2)]),(4,[(0,0,2)]),(4,[(1,0,2)]),(4,[(1,0,2),(2,4,1)]),(4,[(1,0,3),(0,4,2)]),(4,[(1,0,2),(2,4,3)]),(4,[(2,0,3)]),(4,[(3,0,2)])])) (TN (
  TL [(4,[(1,0,1)]),(8,[]),(9,[]),(4,[(0,2,3)]),(4,[(0,1,2)]),(4,[(3,1,2)]),(4,[(0,0,2),(1,4,1)]),(4,[(0,0,2),(1,4,3)])]) (
  TL [(4,[(3,0,1)]),(4,[(1,1,3)]),(4,[(1,1,2)]),(4,[(3,1,3),(3,4,2)]),(4,[(2,2,3)]),(4,[(0,2,3),(1,2,3)]),(4,[(1,2,3)]),(4,[(2,2,3),(1,4,1)])]))
noncomputable def s22_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s22_cT.get (0,[]) i
noncomputable def s22_cutAt (i : Nat) : CutV := mkCutF true s22_zAt (s22_cAt i)
noncomputable def s22_kwT : BTree KwD := TN (TN (
  TL [(28,18,24,22,20,26),(26,1,18,9,10,17),(28,10,12,26,24,14),(3,24,1,26,2,25),(3,12,2,13,1,14),(26,1,24,3,10,17),(17,12,1,28,16,13),(26,1,24,3,18,9)]) (
  TL [(9,24,1,26,24,9),(9,18,24,19,1,26),(9,20,24,21,1,28),(17,24,1,26,24,17),(6,24,4,26,2,28),(6,24,20,26,2,28),(9,18,1,26,8,19),(17,10,1,26,16,11)])) (TN (
  TL [(9,20,1,28,8,21),(6,24,4,26,2,17),(6,24,4,26,2,25),(6,24,4,26,2,9),(9,18,8,19,1,26),(17,10,16,11,1,26),(3,12,10,13,1,14),(3,20,2,21,1,22)]) (
  TL [(17,10,24,11,1,26),(17,12,24,13,1,28),(26,1,24,3,2,25),(25,2,1,26,24,3)]))
noncomputable def s22_kwAt (i : Nat) : KwD := s22_kwT.get (0,0,0,0,0,0) i
noncomputable def s22_kcT : BTree (List Nat) := 
  TL [[0,1,2],[4,5,6],[4,7,8],[4,7,22],[12,1,23],[4,26,27]]
noncomputable def s22_kcAt (i : Nat) : List Nat := s22_kcT.get [] i
def s22_permAt : Nat → List Nat
  | 0 => []
  | 1 => [3]
  | _ => []
noncomputable def s22_t : FTabs := ⟨32, s22_cutAt, [(3,8),(6,64),(9,512),(17,131072),(26,67108864),(28,0x10000000),(14,16384),(22,4194304),(13,8192),(21,2097152),(25,33554432),(11,2048),(7,128),(19,524288)], 28, s22_kwAt, 6, s22_kcAt, 2, s22_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s22_W : FTabsP true s22_R s22_T s22_t :=
  ⟨cutsGoodF s22_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s22_T (s22_kwAt j)) 28 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s22_kcAt j).all (fun e => Nat.blt e 28)) 6 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s22_T (s22_permAt j)) 2 0 = true) i (Nat.zero_le i) hi⟩
def s22_st3 (_ : Nat) : List Nat := []
theorem s22_I3 : LevelNF true s22_T 3 0 s22_st3 := by intro j hj; omega
noncomputable def s22_stT4 : BTree (Nat × Nat) := 
  TL [(0x600b00a002009,0)]
noncomputable def s22_st4 (i : Nat) : List Nat := getW swAt (s22_stT4.get (0,0) i)
noncomputable def s22_hT4 : BTree (List Nat) := 
  TL [[8]]
noncomputable def s22_h4 (i : Nat) : List Nat := s22_hT4.get [] i
noncomputable def s22_chk4 (j : Nat) : Bool := stOKF true s22_T s22_t 3 0 s22_st3 (s22_st4 j) (s22_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s22_C4 : sp s22_chk4 1 0 := span_ok (by decide +kernel)
theorem s22_I4 : LevelNF true s22_T 4 1 s22_st4 := levelStepF s22_B s22_W s22_I3 s22_C4
noncomputable def s22_stT5 : BTree (Nat × Nat) := TN (TN (
  TL [(0x400d00a00c002,6),(0xb00400300c002,6),(0xb00400a003002,6),(0x400a00200e001,6),(0xd00a002001009,6),(0xd00a00f002001,6),(0x600b00400a002,0),(0x4002001011010,6)]) (
  TL [(0x18003002001010,6),(0x19014003002001,6),(0x400300200101a,21),(0x1c00300200101b,4),(0x401d003002001,6),(0xd007003002001,30),(0xd003002001013,30),(0x400300201f001,6)])) (TN (
  TL [(0xd002001011009,6),(0x4007003002001,18),(0x4003002001013,18),(0x14007003002001,6),(0x14003002001013,6),(0x15003002001009,6),(0x15003002001009,0),(0x6004003016002,23)]) (
  TL [(0x2000d003002001,33),(0xd003002001009,33),(0x4003022002001,6),(0x3002001023009,13),(0xb003002001009,6),(0x2400d003002001,30),(0xd003002001025,30),(0xd003002001026,0)]))
noncomputable def s22_st5 (i : Nat) : List Nat := getW swAt (s22_stT5.get (0,0) i)
noncomputable def s22_hT5 : BTree (List Nat) := TN (TN (
  TL [[0x8007004,0xfa481803e9202,4104966],[33587204],[16389],[],[32775,61442567],[32771,4116995],[83918852,0xfa40083a98b81,0xfb42103a99383,4120710],[]]) (
  TL [[11],[0x400601500a,0xfa302803f2408],[32772,4131850],[3],[0x600b003],[10,4098828],[4,4107268],[4]])) (TN (
  TL [[32775],[16394],[],[],[6,4129796],[8],[32772,4130824],[2]]) (
  TL [[16386],[16386],[4],[16386],[16392,61442566],[67231754,0xfa302803f0c08,4105230],[4,0xfc302c03ea404],[4,0xfc202003ea003]]))
noncomputable def s22_h5 (i : Nat) : List Nat := s22_hT5.get [] i
noncomputable def s22_chk5 (j : Nat) : Bool := stOKF true s22_T s22_t 4 1 s22_st4 (s22_st5 j) (s22_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s22_C5_0 : sp s22_chk5 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s22_C5_1 : sp s22_chk5 8 8 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s22_C5_2 : sp s22_chk5 8 16 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s22_C5_3 : sp s22_chk5 8 24 := span_ok (by decide +kernel)
theorem s22_C5 : sp s22_chk5 32 0 := (range_split s22_C5_0 (range_split s22_C5_1 (range_split s22_C5_2 s22_C5_3)))
theorem s22_I5 : LevelNF true s22_T 5 32 s22_st5 := levelStepF s22_B s22_W s22_I4 s22_C5
noncomputable def s22_stT6 : BTree (Nat × Nat) := TN (TN (TN (TN (
  TL [(0x6004027002001,0),(0x28004003002001,0),(0x6003002001029,0),(0x600400a00c002,0),(0x400302a002001,6),(0x400300200102b,6),(0xd00300c002001,24580),(0x600402c002001,0)]) (
  TL [(0x45004003002001,0),(0x4046003002001,6),(0x6046003002001,0),(0x4003002047001,6),(0x400300200e001,6),(0x3002001023009,24580),(0xd003002001009,6),(0x3002001023041,4)])) (
  TL [(0x4003002001009,94214),(0x4003002001037,94214),(0x4014003002001,6),(0x6014003002001,0),(0x4003002001038,0),(0x4003039002001,6),(0x600403a002001,0),(0x700300200101b,24580)])) (TN (TN (
  TL [(0x4002030001011,6),(0x4002001011009,6),(0x400d002001011,6),(0x4003031002001,6),(0x6004003031001,0),(0x6004003001032,0),(0x6004033002001,0),(0x12004003002001,0)]) (
  TL [(0x400304b002001,6),(0x400d003002001,6)])) (
  TL [(0x4040003002001,6),(0xd007003002001,24580),(0x4007003002001,122886),(0x7003002001041,24580),(0x4003002042001,6),(0x4043003002001,6),(0xd003002001013,24580),(0x4003002001013,122886)]))) (TN (TN (TN (
  TL [(0x600400a00202d,0),(0x400300202e001,6),(0xd00300200102f,24580),(0xd00a003002001,24580),(0x400a002001009,6),(0x400a00f002001,6),(0x400d00a002001,6),(0x600400a002001,0)]) (
  TL [(0x4048003002001,6),(0x4003002049001,6),(0x400304a002001,6),(0xb004003002001,6),(0x400d003002001,24612),(0xd003002001025,24580),(0x1e00d003002001,0),(0x4003002001026,6)])) (
  TL [(0x300200101301b,24580),(0x400300200103b,6),(0x700300200103c,24580),(0x300200103c013,24580),(0x300200103c009,6),(0x300203d00103c,24580),(0x300200103e009,24580),(0x400300200103f,6)])) (TN (
  TL [(0x6003002001034,0),(0x7003002001035,24580),(0x3002001035013,24580),(0x4007003002001,24600),(0x4003002001013,24600),(0x18003002001009,6),(0x4003002001036,6),(0x4003002030001,94214)]) (
  TL [(0x3002001013041,24580),(0x4003016002001,6),(0x4003002001009,6),(0x4003002001010,6),(0x20004003002001,135174),(0x4003002001009,135174),(0x6004002001044,0),(0x400d003002001,33)])))
noncomputable def s22_st6 (i : Nat) : List Nat := getW swAt (s22_stT6.get (0,0) i)
noncomputable def s22_hT6 : BTree (List Nat) := TN (TN (TN (TN (
  TL [[0x4003002001],[0x6004002001],[0x7004002001],[0x1008004007,0xfa201803e9805,61442121],[0x100500200100a004,0xb006003],[0x100600300500a004,11],[0x100800200100a004,24587,0xea6680c3a98a02,0xfa483003e9208,4104972],[0x7004003001]]) (
  TL [[0x6002004],[0x1001006007008002,67121157],[0x8007006002],[0x100300500a001004,0x600b002,4100097],[0x100500600100200a,0xb01c004003,0xea6e6083ab2980,0xfd260c03ef382,4124682],[0xb00600400a,61552916],[0x700600200a004,0xea82e183a9c986,0xeac662c3ab4987,61553547],[0x1007002004008006,11,4098496]])) (
  TL [[67149830,0xfaf01403f1404],[0x400a003006,0xfad01403f1c04],[0x100200100a006004,12293,0xea98e2003ef006],[0x1500a008006004,0xea929103aa3944,0xeaac9143aa9945,0xfa801c3aa7386],[0x16006004,4100103],[0x1003005006004001,2],[0x6004003001],[0x6001005003,0xeaae44c03e9403]])) (TN (TN (
  TL [[0x100100d005004007,8,61473739],[0x100100500e007004,8,0xfbaf1003e90c4,61475022],[0x100100500800c004,7,0xea82e2803e9009,61477771],[0x100500f004008001,3,4124678],[0xf008004001,4124676],[0x7004002001],[0x7004003001],[0x10006004001,0xea8a9103aa1944]]) (
  TL [[0x100100200a006008,0x4003005020],[0x100a002001006004,50352139,4100102]])) (
  TL [[0x100100d00700a003,0xb006005002,0xeab0a0c3aac982,4106254],[0xa005002003,0xfcac3c03e9208,61528596],[50356228,0xfaa44003ea90f,0xeab644803e9011],[0x400a003006,4115459],[0x100a001009003002,0x600b004],[0x100100e00200a003,45062,0xfbe60c03e9002,4107214],[0x100b00600a004002,12293,0xfa483003e9003,61532692],[0x3005004002,0xeaba44803eac05]]))) (TN (TN (TN (
  TL [[67112967],[0x100500a002001004,0x700b006003],[0x100b00600a002004,8,0xfa483003e9003],[0x100100c00400a003,0x600b005,0xfa4c3c3a9aa03],[0x8001007004,0xea70f1003e90c4,61458638],[0x8001003007004,0xfb0f2c03e90cb,61462734],[0x100700100c008004,3,0xfb67083a989c0,0xfa40183a9ea02,0xea74e203a9cb87,0xea7622803e9009,61464715],[0x4007003001]]) (
  TL [[0x1001006007008003,83902466],[0x1001002007003004,24587],[0x101d00100a007003,0xb004005002,0xfd460c03ec001],[0x100500200a008004,3,0xea6a7043a999c0,0xead2e183a9ea01,0xead4e2003e9007],[0x100c00b00600400a,2,0xead684c03f2c0d],[0xb00200a006004,0xeada85003e9203],[0x1e00a004,0xeaba9103aad944,0xeada9143ab5945,0xfa801c3ab7b86,20493193],[0x1005001002006004,3,61569294]])) (
  TL [[0x5003002001,4129280],[0x100500200a008004,45059,4100097],[67121162],[0x300500200a004],[0x100800a001002004,7],[33595396],[0x600800400b00a],[0x1005001007019003,0x600b00400a]])) (TN (
  TL [[0x11008004001,4100103],[0x100a001005002003,4,0xfa500c03ef201,0xfa50143aa1a05],[0x5003001002,0xfbc81c03ef200,0xfa50283aa2a0a],[3,0xea9045003eb810,4100884],[0x3005002004,0xfa501003efc03,0xfa4c503aa5114],[0x7002008001004,0xea9633803e9803,61499662],[0x1002003005001004,0x1400600b],[0x400a002001006,0xeaa50243aa7a00,4125706]]) (
  TL [[0x6005003002,0xfab02803ef000],[0x1003005007002004,24587,61503940],[0x100500100a002004,0x700b006003],[0x100100700b00200a,67121157,0xea7ee183aaf9c0,61507975],[0x101a006004007002,27,0xfbc4443ab0910,0xfa444c03ee912],[0x700e00600400a,0xeac644803eec04],[0x7003004],[0x100b002004006008,7,0xeac6e1c3ab0987,4141069]])))
noncomputable def s22_h6 (i : Nat) : List Nat := s22_hT6.get [] i
noncomputable def s22_chk6 (j : Nat) : Bool := stOKF true s22_T s22_t 5 32 s22_st5 (s22_st6 j) (s22_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s22_C6_0 : sp s22_chk6 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s22_C6_1 : sp s22_chk6 8 8 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s22_C6_2 : sp s22_chk6 8 16 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s22_C6_3 : sp s22_chk6 8 24 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s22_C6_4 : sp s22_chk6 8 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s22_C6_5 : sp s22_chk6 8 40 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s22_C6_6 : sp s22_chk6 8 48 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s22_C6_7 : sp s22_chk6 8 56 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s22_C6_8 : sp s22_chk6 8 64 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s22_C6_9 : sp s22_chk6 8 72 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s22_C6_10 : sp s22_chk6 2 80 := span_ok (by decide +kernel)
theorem s22_C6 : sp s22_chk6 82 0 := (range_split s22_C6_0 (range_split s22_C6_1 (range_split s22_C6_2 (range_split s22_C6_3 (range_split s22_C6_4 (range_split s22_C6_5 (range_split s22_C6_6 (range_split s22_C6_7 (range_split s22_C6_8 (range_split s22_C6_9 s22_C6_10))))))))))
theorem s22_I6 : LevelNF true s22_T 6 82 s22_st6 := levelStepF s22_B s22_W s22_I5 s22_C6
noncomputable def s22_stT7 : BTree (Nat × Nat) := TN (TN (
  TL [(0x4003002001005,6),(0x400300c002001,6),(0x400300200102d,6),(0x400300200102f,6),(0x400a003002001,6),(0x600400a002001,0),(0x400300200104c,6),(0x6004002001011,0)]) (
  TL [(0x400300200104d,6),(0x4003002001009,6),(0x4e004003002001,6),(0x4003002001037,6),(0x400d003002001,6),(0x6004003002001,30),(0x4003002001041,6)])) (
  TL [(0x4003002001035,6),(0x18004003002001,6),(0x400300200101b,6),(0x400300200103c,6),(0x4007003002001,6),(0x4003002001013,6),(0x4003002030001,6),(0x20004003002001,6)])
noncomputable def s22_st7 (i : Nat) : List Nat := getW swAt (s22_stT7.get (0,0) i)
noncomputable def s22_hT7 : BTree (List Nat) := TN (TN (
  TL [[0x1005003004002001,0x7008006,0xea6880c3a98a02,0xea668103a9ac03,61453316],[0x1009004007002001,24584,0xea6e8081388802,0xfa2d2003e9b47,0xea7232803e980a,0xfa202c3a9dbca,0xea78f2c3a9d0cb,61466702],[0x1007008002004001,0x6005003,0xea7e80813889c1,61475334],[0x1008007004001002,0x6005003,0xea86f0c13889c0,0x4e22e183aa23c4,61483086],[0x1004007005001003,0x6002008,0x4e2633413890cc,61487182],[0x1003001008004007,5,0xea6e7001388940,0xea92d143aa0ac0,0xea9611c3aa5346,0xea9a1243aa6048],[0x1006004007003001,8,61504002],[0x8004001005,0x4e220103aa79c0,0xeaa6d1c3aa8847,0xeaa8d203aa9048,61515849]]) (
  TL [[0x1003007008006002,16389,0xeb66f0c3ad9203,61713411],[0x100e00a002007004,24581,0xeb6e70003e9800,0x4e2a3103a9dac0,0xeb74f1003f0004,0xea9261803e9805,0xead661c3aa9b86,0xeae25203ac4b87,0xeb5652c3ac6b48,0xeb7a3383addb4b,61735886],[0x1002001007003004,6,61739214],[0x1001005007004003,40966,0xeb8cf103ae19c0,0xfaad203ab9948],[0x100800c00a006004,0x300500200b,0xea8ad003a9e940,0xea9a6043aa3941,0xfca0083aaab81,0xeb06e083ae3982,0xeb3a9143ac9945,0x4e2a0183ae4946,0xeb6061c3ae5a46,0xeb5e6203adeb87,0xfa80243adf388,61762062],[0x100500201f006004,3,0xeb3e9143aca945,0xeb9a4303ae7b88],[0x100200a008006004,0x1d005003,0xeba6f0c3ae89c1,0xeb429243acb949,61733771]])) (
  TL [[0x1003002008004001,0x12006005,0xeab28043aab9c1,0xeaba8083aae401,0xeac50103aafa04,0xeaca9243ab1949],[0x1002013008001004,0x6003005,0xead29143ab3945,0xeadae1c3ab5b86,0xeae4d203ab8048,0xeaec3383aba34b,0xeaf2c383abc10e],[0x1003002006004001,94213,0xeafa8083abd9c1,0xeb029243abf949],[0x1002018008001004,0x6003005,0xeb063103a9dac1,0xeb0e9243ac2949,0xeb1612c3ac4b8a,0xfc0d343ac734b],[0x1001005007002003,24580,0xeac610c3ac7b82,0xeb0090c3ab3943,0xeac81103ac2b43,0xeafe9103ab4144,0xeb223303ac3344,0xeb261383ac90cd,0xeb2e9383aca94e,61653838],[0x1004001005003002,6,0xeb36f0c3acc9c0,0xeaca11c3ace3c4,0xeb0491c3ab4947,0xeacc1203ac3b47,0xeb029203ab5148,0xeb3a1383ac4348,0xeb429383acf94e,61674318],[0x1003001007004002,0xa006005,0xeaa2e083ad1980,0xeb18d103ab7944,0xeb50f203ad2bc7],[0x1003005007002004,24603,0xeb525203ad2b87,0xeb5b0283ad6348,0x4e283383ad80cd]])
noncomputable def s22_h7 (i : Nat) : List Nat := s22_hT7.get [] i
noncomputable def s22_chk7 (j : Nat) : Bool := stOKF true s22_T s22_t 6 82 s22_st6 (s22_st7 j) (s22_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s22_C7_0 : sp s22_chk7 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s22_C7_1 : sp s22_chk7 8 8 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s22_C7_2 : sp s22_chk7 7 16 := span_ok (by decide +kernel)
theorem s22_C7 : sp s22_chk7 23 0 := (range_split s22_C7_0 (range_split s22_C7_1 s22_C7_2))
theorem s22_I7 : LevelNF true s22_T 7 23 s22_st7 := levelStepF s22_B s22_W s22_I6 s22_C7
noncomputable def s22_stT8 : BTree (Nat × Nat) := 
  TL [(0x6004003002001,0)]
noncomputable def s22_st8 (i : Nat) : List Nat := getW swAt (s22_stT8.get (0,0) i)
noncomputable def s22_hT8 : BTree (List Nat) := 
  TL [[5,0xea665003a98840,0xea6ed003a9aa40,0xea766043a9c941,0xea7ee043a9ea41,0xea865083aa0842,0xea8ed083aa3242,0xea8850c3aa1043,0xea90d0c3aa2a43,0xea969103aa4944,0xea9e5143aa6845,0xeaa6d143aa9245,0xeaa05183aa7046,0xeaa8d183aa8a46,0xeaaed1c3aaa947,0xeab0d203aab148,0xeab65243aac849,0xeabcd243aaea49]]
noncomputable def s22_h8 (i : Nat) : List Nat := s22_hT8.get [] i
noncomputable def s22_chk8 (j : Nat) : Bool := stOKF true s22_T s22_t 7 23 s22_st7 (s22_st8 j) (s22_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s22_C8 : sp s22_chk8 1 0 := span_ok (by decide +kernel)
theorem s22_I8 : LevelNF true s22_T 8 1 s22_st8 := levelStepF s22_B s22_W s22_I7 s22_C8
theorem s22_L : LowN true s22_R s22_T 9 := lowSearchF s22_B s22_I8 (by omega) (by decide +kernel)

def s21_T : Nat := 0xe880e880e880e880
def s21_R : List Nat := [0, 1, 2, 3]
def s21_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
theorem s21_S0 : SliceN true s21_R s21_T (0xcccccccccccccccc,4,[0, 2, 3]) := mkSlice (w:=2) s21_B s10_B s10_L (by decide +kernel)
theorem s21_S1 : SliceN true s21_R s21_T (0xaaaaaaaaaaaaaaaa,4,[1, 2, 3]) := mkSlice (w:=1) s21_B s10_B s10_L (by decide +kernel)
theorem s21_S2 : SliceN true s21_R s21_T (0xf0f0f0f0f0f0f0f0,4,[0, 1, 3]) := mkSlice (w:=4) s21_B s10_B s10_L (by decide +kernel)
theorem s21_S3 : SliceN true s21_R s21_T (0xff00ff00ff00ff00,4,[0, 1, 2]) := mkSlice (w:=8) s21_B s10_B s10_L (by decide +kernel)
def s21_zAt : Nat → SliceD
  | 0 => (0xcccccccccccccccc,4,[0,2,3])
  | 1 => (0xaaaaaaaaaaaaaaaa,4,[1,2,3])
  | 2 => (0xf0f0f0f0f0f0f0f0,4,[0,1,3])
  | 3 => (0xff00ff00ff00ff00,4,[0,1,2])
  | _ => (0,0,[])
theorem s21_Y : ∀ i < 4, SliceN true s21_R s21_T (s21_zAt i) := by
  intro i hi; interval_cases i
  · exact s21_S0
  · exact s21_S1
  · exact s21_S2
  · exact s21_S3
noncomputable def s21_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[]),(1,[]),(2,[]),(3,[])]
noncomputable def s21_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s21_cT.get (0,[]) i
noncomputable def s21_cutAt (i : Nat) : CutV := mkCutF true s21_zAt (s21_cAt i)
noncomputable def s21_kwT : BTree KwD := 
  TL [(11,12,10,13,9,14),(7,12,6,13,5,14)]
noncomputable def s21_kwAt (i : Nat) : KwD := s21_kwT.get (0,0,0,0,0,0) i
noncomputable def s21_kcAt (_ : Nat) : List Nat := []
def s21_permAt : Nat → List Nat
  | 0 => []
  | 1 => [2]
  | 2 => [1]
  | 3 => [2,1]
  | 4 => [0]
  | 5 => [0,2]
  | 6 => [0,1]
  | 7 => [0,2,1]
  | 8 => [1,2,0,1]
  | _ => []
noncomputable def s21_t : FTabs := ⟨4, s21_cutAt, [(7,128),(11,2048),(13,8192),(14,16384)], 2, s21_kwAt, 0, s21_kcAt, 9, s21_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s21_W : FTabsP true s21_R s21_T s21_t :=
  ⟨cutsGoodF s21_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s21_T (s21_kwAt j)) 2 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s21_kcAt j).all (fun e => Nat.blt e 2)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s21_T (s21_permAt j)) 9 0 = true) i (Nat.zero_le i) hi⟩
def s21_st2 (_ : Nat) : List Nat := []
theorem s21_I2 : LevelNF true s21_T 2 0 s21_st2 := by intro j hj; omega
noncomputable def s21_stT3 : BTree (Nat × Nat) := 
  TL [(0x405004f005,0)]
noncomputable def s21_st3 (i : Nat) : List Nat := getW swAt (s21_stT3.get (0,0) i)
noncomputable def s21_hT3 : BTree (List Nat) := 
  TL [[8193]]
noncomputable def s21_h3 (i : Nat) : List Nat := s21_hT3.get [] i
noncomputable def s21_chk3 (j : Nat) : Bool := stOKF true s21_T s21_t 2 0 s21_st2 (s21_st3 j) (s21_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s21_C3 : sp s21_chk3 1 0 := span_ok (by decide +kernel)
theorem s21_I3 : LevelNF true s21_T 3 1 s21_st3 := levelStepF s21_B s21_W s21_I2 s21_C3
noncomputable def s21_stT4 : BTree (Nat × Nat) := 
  TL [(0x400300204f005,0)]
noncomputable def s21_st4 (i : Nat) : List Nat := getW swAt (s21_stT4.get (0,0) i)
noncomputable def s21_hT4 : BTree (List Nat) := 
  TL [[12289,61442311]]
noncomputable def s21_h4 (i : Nat) : List Nat := s21_hT4.get [] i
noncomputable def s21_chk4 (j : Nat) : Bool := stOKF true s21_T s21_t 3 1 s21_st3 (s21_st4 j) (s21_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s21_C4 : sp s21_chk4 1 0 := span_ok (by decide +kernel)
theorem s21_I4 : LevelNF true s21_T 4 1 s21_st4 := levelStepF s21_B s21_W s21_I3 s21_C4
noncomputable def s21_stT5 : BTree (Nat × Nat) := 
  TL [(0x4003002001005,0)]
noncomputable def s21_st5 (i : Nat) : List Nat := getW swAt (s21_stT5.get (0,0) i)
noncomputable def s21_hT5 : BTree (List Nat) := 
  TL [[0x4003002001,0xfa400c03e8802,0xea643183a988c5,0xea6c3203a9a8c7]]
noncomputable def s21_h5 (i : Nat) : List Nat := s21_hT5.get [] i
noncomputable def s21_chk5 (j : Nat) : Bool := stOKF true s21_T s21_t 4 1 s21_st4 (s21_st5 j) (s21_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s21_C5 : sp s21_chk5 1 0 := span_ok (by decide +kernel)
theorem s21_I5 : LevelNF true s21_T 5 1 s21_st5 := levelStepF s21_B s21_W s21_I4 s21_C5
noncomputable def s21_stT6 : BTree (Nat × Nat) := 
  TL [(0x4003002001,0)]
noncomputable def s21_st6 (i : Nat) : List Nat := getW swAt (s21_stT6.get (0,0) i)
noncomputable def s21_hT6 : BTree (List Nat) := 
  TL [[0x4003002001,0xea661043a98840,0xea6e10c3a9a042,0xea721143a9c044]]
noncomputable def s21_h6 (i : Nat) : List Nat := s21_hT6.get [] i
noncomputable def s21_chk6 (j : Nat) : Bool := stOKF true s21_T s21_t 5 1 s21_st5 (s21_st6 j) (s21_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s21_C6 : sp s21_chk6 1 0 := span_ok (by decide +kernel)
theorem s21_I6 : LevelNF true s21_T 6 1 s21_st6 := levelStepF s21_B s21_W s21_I5 s21_C6
theorem s21_L : LowN true s21_R s21_T 7 := lowSearchF s21_B s21_I6 (by omega) (by decide +kernel)

def s20_T : Nat := 0xe888e880e888e880
def s20_R : List Nat := [0, 1, 2, 3, 4]
def s20_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
theorem s20_S0 : SliceN true s20_R s20_T (0xffff0000ffff,7,[0, 1, 2, 3]) := mkSlice (w:=0) s20_B s21_B s21_L (by decide +kernel)
def s20_zAt : Nat → SliceD
  | 0 => (0xffff0000ffff,7,[0,1,2,3])
  | _ => (0,0,[])
theorem s20_Y : ∀ i < 1, SliceN true s20_R s20_T (s20_zAt i) := by
  intro i hi; interval_cases i
  · exact s20_S0
noncomputable def s20_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s20_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s20_cT.get (0,[]) i
noncomputable def s20_cutAt (i : Nat) : CutV := mkCutF true s20_zAt (s20_cAt i)
noncomputable def s20_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s20_kcAt (_ : Nat) : List Nat := []
def s20_permAt (_ : Nat) : List Nat := []
noncomputable def s20_t : FTabs := ⟨1, s20_cutAt, [(7,128),(11,2048),(19,524288),(13,8192),(14,16384),(29,0x20000000)], 0, s20_kwAt, 0, s20_kcAt, 0, s20_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s20_W : FTabsP true s20_R s20_T s20_t :=
  ⟨cutsGoodF s20_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s20_T (s20_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s20_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s20_T (s20_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s20_st6 (_ : Nat) : List Nat := []
theorem s20_I6 : LevelNF true s20_T 6 0 s20_st6 := by intro j hj; omega
noncomputable def s20_stT7 : BTree (Nat × Nat) := 
  TL [(0x6004003002001,0)]
noncomputable def s20_st7 (i : Nat) : List Nat := getW swAt (s20_stT7.get (0,0) i)
noncomputable def s20_hT7 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s20_h7 (i : Nat) : List Nat := s20_hT7.get [] i
noncomputable def s20_chk7 (j : Nat) : Bool := stOKF true s20_T s20_t 6 0 s20_st6 (s20_st7 j) (s20_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s20_C7 : sp s20_chk7 1 0 := span_ok (by decide +kernel)
theorem s20_I7 : LevelNF true s20_T 7 1 s20_st7 := levelStepF s20_B s20_W s20_I6 s20_C7
theorem s20_L : LowN true s20_R s20_T 8 := lowSearchF s20_B s20_I7 (by omega) (by decide +kernel)

def s25_T : Nat := 0xfee8fee8fee8fee8
def s25_R : List Nat := [0, 1, 2, 3]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
theorem s25_S0 : SliceN true s25_R s25_T (0x5555555555555555,4,[1, 2, 3]) := mkSlice (w:=0) s25_B s10_B s10_L (by decide +kernel)
theorem s25_S1 : SliceN true s25_R s25_T (0x3333333333333333,4,[0, 2, 3]) := mkSlice (w:=0) s25_B s10_B s10_L (by decide +kernel)
theorem s25_S2 : SliceN true s25_R s25_T (0xf0f0f0f0f0f0f0f,4,[0, 1, 3]) := mkSlice (w:=0) s25_B s10_B s10_L (by decide +kernel)
theorem s25_S3 : SliceN true s25_R s25_T (0xff00ff00ff00ff,4,[0, 1, 2]) := mkSlice (w:=0) s25_B s10_B s10_L (by decide +kernel)
def s25_zAt : Nat → SliceD
  | 0 => (0x5555555555555555,4,[1,2,3])
  | 1 => (0x3333333333333333,4,[0,2,3])
  | 2 => (0xf0f0f0f0f0f0f0f,4,[0,1,3])
  | 3 => (0xff00ff00ff00ff,4,[0,1,2])
  | _ => (0,0,[])
theorem s25_Y : ∀ i < 4, SliceN true s25_R s25_T (s25_zAt i) := by
  intro i hi; interval_cases i
  · exact s25_S0
  · exact s25_S1
  · exact s25_S2
  · exact s25_S3
noncomputable def s25_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[]),(1,[]),(2,[]),(3,[])]
noncomputable def s25_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s25_cT.get (0,[]) i
noncomputable def s25_cutAt (i : Nat) : CutV := mkCutF true s25_zAt (s25_cAt i)
noncomputable def s25_kwT : BTree KwD := 
  TL [(3,4,2,5,1,6),(3,8,2,9,1,10)]
noncomputable def s25_kwAt (i : Nat) : KwD := s25_kwT.get (0,0,0,0,0,0) i
noncomputable def s25_kcAt (_ : Nat) : List Nat := []
def s25_permAt : Nat → List Nat
  | 0 => []
  | 1 => [1]
  | 2 => [2,1]
  | 3 => [1,2]
  | 4 => [1,2,1]
  | 5 => [1,0]
  | 6 => [0,1]
  | 7 => [0,2,1]
  | 8 => [1,2,0,1]
  | 9 => [0,1,2]
  | 10 => [0,1,2,1]
  | _ => []
noncomputable def s25_t : FTabs := ⟨4, s25_cutAt, [(3,8),(5,32),(9,512),(6,64),(12,4096),(10,1024),(7,128)], 2, s25_kwAt, 0, s25_kcAt, 11, s25_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_W : FTabsP true s25_R s25_T s25_t :=
  ⟨cutsGoodF s25_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s25_T (s25_kwAt j)) 2 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s25_kcAt j).all (fun e => Nat.blt e 2)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s25_T (s25_permAt j)) 11 0 = true) i (Nat.zero_le i) hi⟩
def s25_st2 (_ : Nat) : List Nat := []
theorem s25_I2 : LevelNF true s25_T 2 0 s25_st2 := by intro j hj; omega
noncomputable def s25_stT3 : BTree (Nat × Nat) := 
  TL [(0x4e020007001,0)]
noncomputable def s25_st3 (i : Nat) : List Nat := getW swAt (s25_stT3.get (0,0) i)
noncomputable def s25_hT3 : BTree (List Nat) := 
  TL [[12290]]
noncomputable def s25_h3 (i : Nat) : List Nat := s25_hT3.get [] i
noncomputable def s25_chk3 (j : Nat) : Bool := stOKF true s25_T s25_t 2 0 s25_st2 (s25_st3 j) (s25_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C3 : sp s25_chk3 1 0 := span_ok (by decide +kernel)
theorem s25_I3 : LevelNF true s25_T 3 1 s25_st3 := levelStepF s25_B s25_W s25_I2 s25_C3
noncomputable def s25_stT4 : BTree (Nat × Nat) := 
  TL [(0x20018003002001,0)]
noncomputable def s25_st4 (i : Nat) : List Nat := getW swAt (s25_stT4.get (0,0) i)
noncomputable def s25_hT4 : BTree (List Nat) := 
  TL [[8193,61452800]]
noncomputable def s25_h4 (i : Nat) : List Nat := s25_hT4.get [] i
noncomputable def s25_chk4 (j : Nat) : Bool := stOKF true s25_T s25_t 3 1 s25_st3 (s25_st4 j) (s25_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C4 : sp s25_chk4 1 0 := span_ok (by decide +kernel)
theorem s25_I4 : LevelNF true s25_T 4 1 s25_st4 := levelStepF s25_B s25_W s25_I3 s25_C4
noncomputable def s25_stT5 : BTree (Nat × Nat) := 
  TL [(0x400300c002001,0)]
noncomputable def s25_st5 (i : Nat) : List Nat := getW swAt (s25_stT5.get (0,0) i)
noncomputable def s25_hT5 : BTree (List Nat) := 
  TL [[0x4003002001,0xea7670c3a9d1c2,0xea6a7183a9a1c5,0xfa402003e8807]]
noncomputable def s25_h5 (i : Nat) : List Nat := s25_hT5.get [] i
noncomputable def s25_chk5 (j : Nat) : Bool := stOKF true s25_T s25_t 4 1 s25_st4 (s25_st5 j) (s25_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C5 : sp s25_chk5 1 0 := span_ok (by decide +kernel)
theorem s25_I5 : LevelNF true s25_T 5 1 s25_st5 := levelStepF s25_B s25_W s25_I4 s25_C5
noncomputable def s25_stT6 : BTree (Nat × Nat) := 
  TL [(0x4003002001,0)]
noncomputable def s25_st6 (i : Nat) : List Nat := getW swAt (s25_stT6.get (0,0) i)
noncomputable def s25_hT6 : BTree (List Nat) := 
  TL [[0x4003002001,0xea645043a98940,0xea6e50c3a99942,0xea725143a9c144]]
noncomputable def s25_h6 (i : Nat) : List Nat := s25_hT6.get [] i
noncomputable def s25_chk6 (j : Nat) : Bool := stOKF true s25_T s25_t 5 1 s25_st5 (s25_st6 j) (s25_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C6 : sp s25_chk6 1 0 := span_ok (by decide +kernel)
theorem s25_I6 : LevelNF true s25_T 6 1 s25_st6 := levelStepF s25_B s25_W s25_I5 s25_C6
theorem s25_L : LowN true s25_R s25_T 7 := lowSearchF s25_B s25_I6 (by omega) (by decide +kernel)

def s24_T : Nat := 0xfee8eae8fee8eae8
def s24_R : List Nat := [0, 1, 2, 3, 4]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,10,26)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
theorem s24_S0 : SliceN true s24_R s24_T (0xffff0000ffff0000,7,[0, 1, 2, 3]) := mkSlice (w:=16) s24_B s25_B s25_L (by decide +kernel)
def s24_zAt : Nat → SliceD
  | 0 => (0xffff0000ffff0000,7,[0,1,2,3])
  | _ => (0,0,[])
theorem s24_Y : ∀ i < 1, SliceN true s24_R s24_T (s24_zAt i) := by
  intro i hi; interval_cases i
  · exact s24_S0
noncomputable def s24_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s24_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s24_cT.get (0,[]) i
noncomputable def s24_cutAt (i : Nat) : CutV := mkCutF true s24_zAt (s24_cAt i)
noncomputable def s24_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s24_kcAt (_ : Nat) : List Nat := []
def s24_permAt (_ : Nat) : List Nat := []
noncomputable def s24_t : FTabs := ⟨1, s24_cutAt, [(3,8),(5,32),(9,512),(26,67108864),(6,64),(19,524288),(28,0x10000000),(14,16384),(21,2097152),(25,33554432)], 0, s24_kwAt, 0, s24_kcAt, 0, s24_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s24_W : FTabsP true s24_R s24_T s24_t :=
  ⟨cutsGoodF s24_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s24_T (s24_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s24_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s24_T (s24_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s24_st6 (_ : Nat) : List Nat := []
theorem s24_I6 : LevelNF true s24_T 6 0 s24_st6 := by intro j hj; omega
noncomputable def s24_stT7 : BTree (Nat × Nat) := 
  TL [(0x6004003002001,0)]
noncomputable def s24_st7 (i : Nat) : List Nat := getW swAt (s24_stT7.get (0,0) i)
noncomputable def s24_hT7 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s24_h7 (i : Nat) : List Nat := s24_hT7.get [] i
noncomputable def s24_chk7 (j : Nat) : Bool := stOKF true s24_T s24_t 6 0 s24_st6 (s24_st7 j) (s24_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s24_C7 : sp s24_chk7 1 0 := span_ok (by decide +kernel)
theorem s24_I7 : LevelNF true s24_T 7 1 s24_st7 := levelStepF s24_B s24_W s24_I6 s24_C7
theorem s24_L : LowN true s24_R s24_T 8 := lowSearchF s24_B s24_I7 (by omega) (by decide +kernel)

def s26_T : Nat := 0xeaa8c080eaa8c080
def s26_R : List Nat := [0, 1, 2, 3, 4]
def s26_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,6,14),(4,3,19)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
theorem s26_S0 : SliceN true s26_R s26_T (0xffff0000ffff0000,6,[0, 1, 2, 3]) := mkSlice (w:=16) s26_B s23_B s23_L (by decide +kernel)
def s26_zAt : Nat → SliceD
  | 0 => (0xffff0000ffff0000,6,[0,1,2,3])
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
noncomputable def s26_t : FTabs := ⟨1, s26_cutAt, [(7,128),(14,16384),(19,524288),(25,33554432),(21,2097152)], 0, s26_kwAt, 0, s26_kcAt, 0, s26_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s26_W : FTabsP true s26_R s26_T s26_t :=
  ⟨cutsGoodF s26_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s26_T (s26_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s26_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s26_T (s26_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s26_st5 (_ : Nat) : List Nat := []
theorem s26_I5 : LevelNF true s26_T 5 0 s26_st5 := by intro j hj; omega
noncomputable def s26_stT6 : BTree (Nat × Nat) := 
  TL [(0x6004003002001,0)]
noncomputable def s26_st6 (i : Nat) : List Nat := getW swAt (s26_stT6.get (0,0) i)
noncomputable def s26_hT6 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s26_h6 (i : Nat) : List Nat := s26_hT6.get [] i
noncomputable def s26_chk6 (j : Nat) : Bool := stOKF true s26_T s26_t 5 0 s26_st5 (s26_st6 j) (s26_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s26_C6 : sp s26_chk6 1 0 := span_ok (by decide +kernel)
theorem s26_I6 : LevelNF true s26_T 6 1 s26_st6 := levelStepF s26_B s26_W s26_I5 s26_C6
theorem s26_L : LowN true s26_R s26_T 7 := lowSearchF s26_B s26_I6 (by omega) (by decide +kernel)

def s17_T : Nat := 0xeae8eae8eae8eae8
def s17_R : List Nat := [0, 1, 2, 3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
theorem s17_S0 : SliceN true s17_R s17_T (0xff00ff00ff00ff,4,[0, 1, 2]) := mkSlice (w:=0) s17_B s10_B s10_L (by decide +kernel)
def s17_zAt : Nat → SliceD
  | 0 => (0xff00ff00ff00ff,4,[0,1,2])
  | _ => (0,0,[])
theorem s17_Y : ∀ i < 1, SliceN true s17_R s17_T (s17_zAt i) := by
  intro i hi; interval_cases i
  · exact s17_S0
noncomputable def s17_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s17_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s17_cT.get (0,[]) i
noncomputable def s17_cutAt (i : Nat) : CutV := mkCutF true s17_zAt (s17_cAt i)
noncomputable def s17_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s17_kcAt (_ : Nat) : List Nat := []
def s17_permAt (_ : Nat) : List Nat := []
noncomputable def s17_t : FTabs := ⟨1, s17_cutAt, [(3,8),(5,32),(6,64),(9,512),(14,16384)], 0, s17_kwAt, 0, s17_kcAt, 0, s17_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s17_W : FTabsP true s17_R s17_T s17_t :=
  ⟨cutsGoodF s17_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s17_T (s17_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s17_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s17_T (s17_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s17_st3 (_ : Nat) : List Nat := []
theorem s17_I3 : LevelNF true s17_T 3 0 s17_st3 := by intro j hj; omega
noncomputable def s17_stT4 : BTree (Nat × Nat) := 
  TL [(0x4003002001,0)]
noncomputable def s17_st4 (i : Nat) : List Nat := getW swAt (s17_stT4.get (0,0) i)
noncomputable def s17_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s17_h4 (i : Nat) : List Nat := s17_hT4.get [] i
noncomputable def s17_chk4 (j : Nat) : Bool := stOKF true s17_T s17_t 3 0 s17_st3 (s17_st4 j) (s17_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s17_C4 : sp s17_chk4 1 0 := span_ok (by decide +kernel)
theorem s17_I4 : LevelNF true s17_T 4 1 s17_st4 := levelStepF s17_B s17_W s17_I3 s17_C4
theorem s17_L : LowN true s17_R s17_T 5 := lowSearchF s17_B s17_I4 (by omega) (by decide +kernel)

def s0_T : Nat := 0xfee8eae8fec08080
def s0_R : List Nat := [0, 1, 2, 3, 4, 5]
def s0_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,17,25),(4,6,22),(5,3,35)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
theorem s0_S0 : SliceN true s0_R s0_T (0x5555555555555555,7,[1, 2, 4, 3, 5]) := mkSlice (w:=0) s0_B s1_B s1_L (by decide +kernel)
theorem s0_S1 : SliceN true s0_R s0_T (0xaaaaaaaaaaaaaaaa,7,[3, 5, 1, 2, 4]) := mkSlice (w:=1) s0_B s13_B s13_L (by decide +kernel)
theorem s0_S2 : SliceN true s0_R s0_T (0xf0f0f0f0f0f0f0f0,7,[4, 1, 0, 5, 3]) := mkSlice (w:=4) s0_B s13_B s13_L (by decide +kernel)
theorem s0_S3 : SliceN true s0_R s0_T (0x3333333333333333,6,[0, 3, 2, 4, 5]) := mkSlice (w:=0) s0_B s19_B s19_L (by decide +kernel)
theorem s0_S4 : SliceN true s0_R s0_T (0xff00ff00ff00ff00,9,[4, 0, 5, 1, 2]) := mkSlice (w:=8) s0_B s22_B s22_L (by decide +kernel)
theorem s0_S5 : SliceN true s0_R s0_T (0xff00ff00ff00ff,8,[1, 2, 0, 5, 4]) := mkSlice (w:=0) s0_B s20_B s20_L (by decide +kernel)
theorem s0_S6 : SliceN true s0_R s0_T (0xffff0000ffff0000,8,[3, 1, 2, 0, 5]) := mkSlice (w:=16) s0_B s24_B s24_L (by decide +kernel)
theorem s0_S7 : SliceN true s0_R s0_T (0xffff0000ffff,8,[0, 5, 1, 2, 3]) := mkSlice (w:=0) s0_B s20_B s20_L (by decide +kernel)
theorem s0_S8 : SliceN true s0_R s0_T (0xffffffff00000000,8,[0, 1, 2, 3, 4]) := mkSlice (w:=32) s0_B s24_B s24_L (by decide +kernel)
theorem s0_S9 : SliceN true s0_R s0_T (0xffffffff,7,[4, 1, 2, 0, 3]) := mkSlice (w:=0) s0_B s26_B s26_L (by decide +kernel)
theorem s0_S10 : SliceN true s0_R s0_T (0xf0f0f0f0f0f0f0f,6,[0, 3, 1, 4, 5]) := mkSlice (w:=0) s0_B s19_B s19_L (by decide +kernel)
theorem s0_S11 : SliceN true s0_R s0_T (0x5555555500000000,5,[1, 2, 3, 4]) := mkSlice (w:=32) s0_B s12_B s12_L (by decide +kernel)
theorem s0_S12 : SliceN true s0_R s0_T (0x5500550055005500,5,[4, 1, 2, 5]) := mkSlice (w:=8) s0_B s9_B s9_L (by decide +kernel)
theorem s0_S13 : SliceN true s0_R s0_T (0x3333000033330000,5,[3, 0, 2, 5]) := mkSlice (w:=16) s0_B s9_B s9_L (by decide +kernel)
theorem s0_S14 : SliceN true s0_R s0_T (0x55555555,5,[4, 1, 2, 3]) := mkSlice (w:=0) s0_B s11_B s11_L (by decide +kernel)
theorem s0_S15 : SliceN true s0_R s0_T (0xcccccccccccccccc,7,[4, 2, 0, 5, 3]) := mkSlice (w:=2) s0_B s13_B s13_L (by decide +kernel)
theorem s0_S16 : SliceN true s0_R s0_T (0xf000f000f000f0,5,[1, 0, 5, 4]) := mkSlice (w:=4) s0_B s17_B s17_L (by decide +kernel)
theorem s0_S17 : SliceN true s0_R s0_T (0xf000f000f000f000,5,[4, 0, 1, 5]) := mkSlice (w:=12) s0_B s18_B s18_L (by decide +kernel)
theorem s0_S18 : SliceN true s0_R s0_T (0xff00ff00,6,[4, 0, 1, 2]) := mkSlice (w:=8) s0_B s23_B s23_L (by decide +kernel)
theorem s0_S19 : SliceN true s0_R s0_T (0xaaaa0000aaaa,5,[5, 1, 2, 3]) := mkSlice (w:=1) s0_B s17_B s17_L (by decide +kernel)
theorem s0_S20 : SliceN true s0_R s0_T (0xaaaa0000aaaa0000,5,[3, 1, 2, 5]) := mkSlice (w:=17) s0_B s18_B s18_L (by decide +kernel)
theorem s0_S21 : SliceN true s0_R s0_T (0xcc00cc00cc00cc,5,[2, 0, 5, 4]) := mkSlice (w:=2) s0_B s17_B s17_L (by decide +kernel)
theorem s0_S22 : SliceN true s0_R s0_T (0xcc00cc00cc00cc00,5,[4, 0, 2, 5]) := mkSlice (w:=10) s0_B s18_B s18_L (by decide +kernel)
theorem s0_S23 : SliceN true s0_R s0_T (0xf0f0f0f00000000,5,[0, 1, 3, 4]) := mkSlice (w:=32) s0_B s9_B s9_L (by decide +kernel)
theorem s0_S24 : SliceN true s0_R s0_T (0x2222222222222222,4,[3, 5, 2, 4]) := mkSlice (w:=1) s0_B s2_B s2_L (by decide +kernel)
theorem s0_S25 : SliceN true s0_R s0_T (0xa0a0a0a0a0a0a0a,4,[3, 5, 1, 4]) := mkSlice (w:=1) s0_B s2_B s2_L (by decide +kernel)
theorem s0_S26 : SliceN true s0_R s0_T (0xffff00000000,5,[0, 1, 2, 3]) := mkSlice (w:=32) s0_B s17_B s17_L (by decide +kernel)
theorem s0_S27 : SliceN true s0_R s0_T (0xcccccccc,4,[2, 4, 3, 0]) := mkSlice (w:=2) s0_B s2_B s2_L (by decide +kernel)
theorem s0_S28 : SliceN true s0_R s0_T (0xffff000000000000,7,[0, 1, 2, 3]) := mkSlice (w:=48) s0_B s25_B s25_L (by decide +kernel)
theorem s0_S29 : SliceN true s0_R s0_T (0xf0000000f0,4,[0, 1, 5]) := mkSlice (w:=4) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S30 : SliceN true s0_R s0_T (0x55550000,4,[1, 2, 3]) := mkSlice (w:=16) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S31 : SliceN true s0_R s0_T (0x5050505050505050,4,[1, 4, 3, 5]) := mkSlice (w:=4) s0_B s2_B s2_L (by decide +kernel)
theorem s0_S32 : SliceN true s0_R s0_T (0x3333333300000000,5,[0, 2, 3, 4]) := mkSlice (w:=32) s0_B s9_B s9_L (by decide +kernel)
theorem s0_S33 : SliceN true s0_R s0_T (0xaa000000aa,4,[1, 2, 5]) := mkSlice (w:=1) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S34 : SliceN true s0_R s0_T (0x3333000000000000,4,[0, 2, 3]) := mkSlice (w:=48) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S35 : SliceN true s0_R s0_T (0x3300330033003300,4,[0, 4, 2, 5]) := mkSlice (w:=8) s0_B s2_B s2_L (by decide +kernel)
def s0_zAt : Nat → SliceD
  | 0 => (0x5555555555555555,7,[1,2,4,3,5])
  | 1 => (0xaaaaaaaaaaaaaaaa,7,[3,5,1,2,4])
  | 2 => (0xf0f0f0f0f0f0f0f0,7,[4,1,0,5,3])
  | 3 => (0x3333333333333333,6,[0,3,2,4,5])
  | 4 => (0xff00ff00ff00ff00,9,[4,0,5,1,2])
  | 5 => (0xff00ff00ff00ff,8,[1,2,0,5,4])
  | 6 => (0xffff0000ffff0000,8,[3,1,2,0,5])
  | 7 => (0xffff0000ffff,8,[0,5,1,2,3])
  | 8 => (0xffffffff00000000,8,[0,1,2,3,4])
  | 9 => (0xffffffff,7,[4,1,2,0,3])
  | 10 => (0xf0f0f0f0f0f0f0f,6,[0,3,1,4,5])
  | 11 => (0x5555555500000000,5,[1,2,3,4])
  | 12 => (0x5500550055005500,5,[4,1,2,5])
  | 13 => (0x3333000033330000,5,[3,0,2,5])
  | 14 => (0x55555555,5,[4,1,2,3])
  | 15 => (0xcccccccccccccccc,7,[4,2,0,5,3])
  | 16 => (0xf000f000f000f0,5,[1,0,5,4])
  | 17 => (0xf000f000f000f000,5,[4,0,1,5])
  | 18 => (0xff00ff00,6,[4,0,1,2])
  | 19 => (0xaaaa0000aaaa,5,[5,1,2,3])
  | 20 => (0xaaaa0000aaaa0000,5,[3,1,2,5])
  | 21 => (0xcc00cc00cc00cc,5,[2,0,5,4])
  | 22 => (0xcc00cc00cc00cc00,5,[4,0,2,5])
  | 23 => (0xf0f0f0f00000000,5,[0,1,3,4])
  | 24 => (0x2222222222222222,4,[3,5,2,4])
  | 25 => (0xa0a0a0a0a0a0a0a,4,[3,5,1,4])
  | 26 => (0xffff00000000,5,[0,1,2,3])
  | 27 => (0xcccccccc,4,[2,4,3,0])
  | 28 => (0xffff000000000000,7,[0,1,2,3])
  | 29 => (0xf0000000f0,4,[0,1,5])
  | 30 => (0x55550000,4,[1,2,3])
  | 31 => (0x5050505050505050,4,[1,4,3,5])
  | 32 => (0x3333333300000000,5,[0,2,3,4])
  | 33 => (0xaa000000aa,4,[1,2,5])
  | 34 => (0x3333000000000000,4,[0,2,3])
  | 35 => (0x3300330033003300,4,[0,4,2,5])
  | _ => (0,0,[])
theorem s0_Y : ∀ i < 36, SliceN true s0_R s0_T (s0_zAt i) := by
  intro i hi; interval_cases i
  · exact s0_S0
  · exact s0_S1
  · exact s0_S2
  · exact s0_S3
  · exact s0_S4
  · exact s0_S5
  · exact s0_S6
  · exact s0_S7
  · exact s0_S8
  · exact s0_S9
  · exact s0_S10
  · exact s0_S11
  · exact s0_S12
  · exact s0_S13
  · exact s0_S14
  · exact s0_S15
  · exact s0_S16
  · exact s0_S17
  · exact s0_S18
  · exact s0_S19
  · exact s0_S20
  · exact s0_S21
  · exact s0_S22
  · exact s0_S23
  · exact s0_S24
  · exact s0_S25
  · exact s0_S26
  · exact s0_S27
  · exact s0_S28
  · exact s0_S29
  · exact s0_S30
  · exact s0_S31
  · exact s0_S32
  · exact s0_S33
  · exact s0_S34
  · exact s0_S35
noncomputable def s0_cT : BTree (Nat × List (Nat × Nat × Nat)) := TN (TN (TN (
  TL [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]) (
  TL [(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(4,[(3,1,3)]),(0,[(0,0,1)])])) (TN (
  TL [(15,[]),(4,[(0,1,3)]),(7,[(0,0,2)]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[])]) (
  TL [(4,[(0,3,4),(2,1,5)]),(4,[(0,3,4)]),(35,[]),(4,[(1,3,4),(0,3,4)])]))) (TN (TN (
  TL [(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(2,[(2,1,2)]),(13,[]),(14,[])]) (
  TL [(9,[(0,1,2)]),(7,[(0,2,3)]),(5,[(0,2,3)]),(6,[(1,1,2)]),(8,[(1,1,2)]),(34,[]),(4,[(0,3,4),(1,5,1)]),(15,[(1,1,2)])])) (
  TL [(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(8,[(1,0,1)]),(27,[])]))
noncomputable def s0_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s0_cT.get (0,[]) i
noncomputable def s0_cutAt (i : Nat) : CutV := mkCutF true s0_zAt (s0_cAt i)
noncomputable def s0_kwT : BTree KwD := TN (TN (
  TL [(7,33,3,37,5,35),(35,5,33,7,3,37),(37,3,5,35,33,7),(28,18,24,22,20,26),(41,19,33,27,9,51),(38,3,6,35,34,7),(7,36,5,38,6,37),(25,6,24,7,9,22)]) (
  TL [(35,5,3,37,33,7)])) (
  TL [(22,13,6,29,20,15),(7,34,3,38,6,35),(22,11,6,27,18,15),(7,33,5,35,3,37),(22,11,18,15,6,27),(26,20,18,28,24,22),(22,24,20,26,18,28),(37,3,33,7,5,35)])
noncomputable def s0_kwAt (i : Nat) : KwD := s0_kwT.get (0,0,0,0,0,0) i
noncomputable def s0_kcT : BTree (List Nat) := 
  TL [[0,1,2],[3,4,5],[6,7,8],[9,7,10],[11,12,8],[13,14,3],[11,15,16]]
noncomputable def s0_kcAt (i : Nat) : List Nat := s0_kcT.get [] i
def s0_permAt : Nat → List Nat
  | 0 => []
  | 1 => [1]
  | _ => []
noncomputable def s0_t : FTabs := ⟨52, s0_cutAt, [(7,128),(25,33554432),(22,4194304),(35,0x800000000),(26,67108864),(37,0x2000000000),(28,0x10000000),(38,0x4000000000),(41,0x20000000000),(15,32768),(58,0x400000000000000),(51,0x8000000000000),(23,8388608),(46,0x400000000000),(53,0x20000000000000),(60,0x1000000000000000),(27,0x8000000),(45,0x200000000000),(54,0x40000000000000),(43,0x80000000000)], 17, s0_kwAt, 7, s0_kcAt, 2, s0_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_W : FTabsP true s0_R s0_T s0_t :=
  ⟨cutsGoodF s0_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s0_T (s0_kwAt j)) 17 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s0_kcAt j).all (fun e => Nat.blt e 17)) 7 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s0_T (s0_permAt j)) 2 0 = true) i (Nat.zero_le i) hi⟩
def s0_st5 (_ : Nat) : List Nat := []
theorem s0_I5 : LevelNF true s0_T 5 0 s0_st5 := by intro j hj; omega
noncomputable def s0_stT6 : BTree (Nat × Nat) := 
  TL [(0x6004007051001,82),(0x4007053050001,6)]
noncomputable def s0_st6 (i : Nat) : List Nat := getW swAt (s0_stT6.get (0,0) i)
noncomputable def s0_hT6 : BTree (List Nat) := 
  TL [[0x1c01b020],[131099]]
noncomputable def s0_h6 (i : Nat) : List Nat := s0_hT6.get [] i
noncomputable def s0_chk6 (j : Nat) : Bool := stOKF true s0_T s0_t 5 0 s0_st5 (s0_st6 j) (s0_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C6 : sp s0_chk6 2 0 := span_ok (by decide +kernel)
theorem s0_I6 : LevelNF true s0_T 6 2 s0_st6 := levelStepF s0_B s0_W s0_I5 s0_C6
noncomputable def s0_stT7 : BTree (Nat × Nat) := TN (
  TL [(0x4003002001054,335878),(0x4003051002001,335878),(0x4007050001055,335878),(0x4003002056001,335878),(0x4007050001057,335878),(0x4007058050001,335878),(0x3053002050001,24580),(0x4007050001059,335878)]) (
  TL [(0x600705000105a,82),(0x600405000105b,82)])
noncomputable def s0_st7 (i : Nat) : List Nat := getW swAt (s0_stT7.get (0,0) i)
noncomputable def s0_hT7 : BTree (List Nat) := TN (
  TL [[0x100401d010001002,0x7008005006009],[0x100202901c00101b,0x100500600b020003,28680,61442567],[0x101400401c02001b,0x2200f015,61442561],[0x1006004003002001,0x1c020007008005],[0x100300402001c01b,0x2200f015014],[0x100f01b03001c004,86036,61446414],[0x100201002901c01b,0x1801702601600a,61446668],[0x101b00f01c024004,86036]]) (
  TL [[0x1b00f004014],[0x101b01501400400f,3,4106240]])
noncomputable def s0_h7 (i : Nat) : List Nat := s0_hT7.get [] i
noncomputable def s0_chk7 (j : Nat) : Bool := stOKF true s0_T s0_t 6 2 s0_st6 (s0_st7 j) (s0_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C7_0 : sp s0_chk7 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C7_1 : sp s0_chk7 2 8 := span_ok (by decide +kernel)
theorem s0_C7 : sp s0_chk7 10 0 := (range_split s0_C7_0 s0_C7_1)
theorem s0_I7 : LevelNF true s0_T 7 10 s0_st7 := levelStepF s0_B s0_W s0_I6 s0_C7
noncomputable def s0_stT8 : BTree (Nat × Nat) := TN (TN (
  TL [(0x400300200105c,335878),(0x400300205d001,335878),(0x400305e002001,6),(0xa00300205f001,0x52006004),(0x300c002001060,0x52006004),(0x4003002061001,335878),(0x4003002001062,335878),(0x306300200102f,0x52006004)]) (
  TL [(0x3002001057013,0x52006004),(0x3058002050001,0x52006004),(0x3002050001059,0x52006004),(0x300205000105a,335878),(0x6004007050001,82),(0x4003002001066,335878),(0x4003002067001,335878)])) (
  TL [(0x300200102f060,0x52006004),(0x4003002001064,335878),(0x3002050001055,0x52006004),(0x7003002001055,0x52006004),(0x3002001055013,0x52006004),(0x4003002001065,335878),(0x3002050001057,0x52006004),(0x7003002001057,0x52006004)])
noncomputable def s0_st8 (i : Nat) : List Nat := getW swAt (s0_stT8.get (0,0) i)
noncomputable def s0_hT8 : BTree (List Nat) := TN (TN (
  TL [[0x100e00c00b001004,0x100600500200300f,0xd00a009008007,32787],[0x101400f003004002,0x1009008007006005,86026],[0x101701601100a002,24],[0x101b00201c00c010,0x100d00300b001004,0x19011017018014,0xea650241388c08,0x3c05c000b016,0x12c600007817],[0x100300200c020010,0x100d01b011004001,0xb00e01700f019,0x2a04c000a013,0x42b50000f014,0x3aa60000f815],[0x100f010003004001,0x1009008007006005,0xc00d00a],[0x100300f00b002004,0x1008007006005001,0x2501b02400a009],[0x100a00200c01001d,0x101501400300b00e,0x400100901e021,0x220341389202,0x32f4c00069d3,0x2ef5000079d4]]) (
  TL [[0x100c00200301b01c,0x101702600d020001,0x1100400900a018,0x280280005809,0x1e72c000a80a,0x48f3000113cb],[0x101b00f01c00b004,0x101400302602f001,21,0xea7a4543a9da0e],[0x101b01c00f00b004,0x1001015014003002,0x1000c03100d,0xea7e848138b40f],[0x101401b00f00b004,0x2602f03301c,0xea8283c138b286],[0x101400f015004003,0x3401b022,0xea7e9003a9d940,0xea72d103a9a844,0xea82e183aa1b85],[0x100300f00b00a004,0x1001002016010009,0x1c008007006005,0x4aa28138b986],[0x100200f00a003004,0x1005014015010001,0x9008007006]])) (
  TL [[0x102000200300c00e,0x101100400101b025,0x1001700f01900d,0x280280005809,0x3c02c000a80a,0x14030001080b,18444],[0x100300f00a001004,0x100800700600500b,0x1600d002009,20486603],[0x102800400101c01b,0x101501400300b011,0x2400202a00f022,0x1a03c3a99a01,0x5703c00133cf,0x30040000b810,0x12c440005111,0xea6a8480010012,84891],[0x100100302401b020,0x101501400b011004,0x2600202202c00f,0x4e290081389c01,0xea6a434138ac03,0x2e05c0006816,0x14460000c017,0x5a66c0004b18],[0x100100301c01b024,0x101702600d002020,0x1100400900a018,0x160243a9ba00,0x2a028000a00a,0x1e02c001100b,0x5ce6c001299b],[0x100300f00a002004,0x100800700600500b,0x16001009],[0x100c00400201c01b,0x101501400300b011,0x1600d00102200f,0x2e040001300f,0x14044000c010,0xea728480004a11],[0x101c00200301b020,0x101400c00b011004,0x2400102200f015,0x4c0583a9c90d,0x2e05c0006816,0x14060000c017,18456]])
noncomputable def s0_h8 (i : Nat) : List Nat := s0_hT8.get [] i
noncomputable def s0_chk8 (j : Nat) : Bool := stOKF true s0_T s0_t 7 10 s0_st7 (s0_st8 j) (s0_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C8_0 : sp s0_chk8 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C8_1 : sp s0_chk8 8 8 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C8_2 : sp s0_chk8 7 16 := span_ok (by decide +kernel)
theorem s0_C8 : sp s0_chk8 23 0 := (range_split s0_C8_0 (range_split s0_C8_1 s0_C8_2))
theorem s0_I8 : LevelNF true s0_T 8 23 s0_st8 := levelStepF s0_B s0_W s0_I7 s0_C8
noncomputable def s0_stT9 : BTree (Nat × Nat) := TN (
  TL [(0x4003002001005,335878),(0x400300c002001,335878),(0x400300200104c,335878),(0x400300200102f,335878),(0x4003002001055,335878),(0x4003002001057,335878),(0x4003002050001,335878),(0x4007003002001,335878)]) (
  TL [(0x4003002001013,335878),(0x400300205f001,335878),(0x4003002001060,335878)])
noncomputable def s0_st9 (i : Nat) : List Nat := getW swAt (s0_stT9.get (0,0) i)
noncomputable def s0_hT9 : BTree (List Nat) := TN (
  TL [[0x101101000c004001,0x100500300201200f,0xa009008007006,0x1a5303a993c2,38928],[0x1018017011001002,0x100500600301a019,0x1f00900a007008,0xea6a4383a9a0cb,0xea72d443a9c051],[0x101400c010003001,0x100600500201100d,0x2200a009008007,0x460343a9dbc1],[0x100f004011001002,0x1003025027026017,0x9008007006005,0x14f143a9f3c2,0xea82d443a9f851],[0x102100a016009001,0x1007006005003011,8200,0xea88f083aa1bc1,0xea8e52c3aa284b,0xea94d2c3aa4a4b],[0x1017016009001002,0x1006005003011018,32775,0xea98f083aa5bc1,0xea9e52c3aa684b,0xeaa4d2c3aa8a4b],[0x100f00b011003004,0x100200101b02a032,0xa00700802f006,0xeaaa9003aa9940,0xea9ad143aa2845,0x120283aabb88,61524491],[0x1022015014011003,0x100602d00200102c,0x900a007008005,0xea9ed143aa3845,61524230]]) (
  TL [[0x101400f011004003,0x1032001002022015,0x9008007006005,0xea9212800053c5,0xeaa2d28001280a],[0x101001100900a004,0x100200102100f016,0x7008005006003,0xea80d083a9b942,61531079],[0x1014015010009003,0x1005011001002021,0x8007006,0xea725183aaebc1,61475654]])
noncomputable def s0_h9 (i : Nat) : List Nat := s0_hT9.get [] i
noncomputable def s0_chk9 (j : Nat) : Bool := stOKF true s0_T s0_t 8 23 s0_st8 (s0_st9 j) (s0_h9 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C9_0 : sp s0_chk9 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C9_1 : sp s0_chk9 3 8 := span_ok (by decide +kernel)
theorem s0_C9 : sp s0_chk9 11 0 := (range_split s0_C9_0 s0_C9_1)
theorem s0_I9 : LevelNF true s0_T 9 11 s0_st9 := levelStepF s0_B s0_W s0_I8 s0_C9
noncomputable def s0_stT10 : BTree (Nat × Nat) := 
  TL [(0x6004003002001,82)]
noncomputable def s0_st10 (i : Nat) : List Nat := getW swAt (s0_stT10.get (0,0) i)
noncomputable def s0_hT10 : BTree (List Nat) := 
  TL [[0x9007008005,0xea665003a98840,0xea6ed003a9b240,0xea685043a99041,0xea70d043a9aa41,0xea76d103a9c844,0xea7e5143a9e845,0xea84d143aa0a45,0xea8cd203aa1848,0xea8ad2c3aa204b]]
noncomputable def s0_h10 (i : Nat) : List Nat := s0_hT10.get [] i
noncomputable def s0_chk10 (j : Nat) : Bool := stOKF true s0_T s0_t 9 11 s0_st9 (s0_st10 j) (s0_h10 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C10 : sp s0_chk10 1 0 := span_ok (by decide +kernel)
theorem s0_I10 : LevelNF true s0_T 10 1 s0_st10 := levelStepF s0_B s0_W s0_I9 s0_C10
theorem s0_L : LowN true s0_R s0_T 11 := lowSearchF s0_B s0_I10 (by omega) (by decide +kernel)

def s28_T : Nat := 0xe888e080e888e080
def s28_R : List Nat := [0, 1, 2, 3, 4]
def s28_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,5,13),(4,3,19)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
theorem s28_L : LowN false s28_R s28_T 7 := lower_down s1_L

def s49_T : Nat := 0xfeeaeac8feeaeac8
def s49_R : List Nat := [0, 1, 2, 3, 4]
def s49_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,1,17)]
theorem s49_B : baseOK s49_T s49_R s49_E = true := by decide +kernel
theorem s49_L : LowN false s49_R s49_T 9 := lower_down s22_L

def s51_T : Nat := 0xfee8eae8fee8eae8
def s51_R : List Nat := [0, 1, 2, 3, 4]
def s51_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,10,26)]
theorem s51_B : baseOK s51_T s51_R s51_E = true := by decide +kernel
theorem s51_L : LowN false s51_R s51_T 8 := lower_down s24_L

def s46_T : Nat := 0xe8a8c800e8a8c800
def s46_R : List Nat := [0, 1, 2, 3, 4]
def s46_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,10,14),(3,3,11),(4,3,19)]
theorem s46_B : baseOK s46_T s46_R s46_E = true := by decide +kernel
theorem s46_L : LowN false s46_R s46_T 6 := lower_down s19_L

def s45_T : Nat := 0xfeeafeeafeeafeea
def s45_R : List Nat := [0, 1, 2, 3]
def s45_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem s45_B : baseOK s45_T s45_R s45_E = true := by decide +kernel
theorem s45_L : LowN false s45_R s45_T 5 := lower_down s18_L

def s36_T : Nat := 0xe8a8e8a8e8a8e8a8
def s36_R : List Nat := [0, 1, 2, 3]
def s36_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
theorem s36_L : LowN false s36_R s36_T 5 := lower_down s9_L

def s29_T : Nat := 0xeac8eac8eac8eac8
def s29_R : List Nat := [0, 1, 2, 3]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
theorem s29_L : LowN false s29_R s29_T 4 := lower_down s2_L

def s47_T : Nat := 0xe888e880e888e880
def s47_R : List Nat := [0, 1, 2, 3, 4]
def s47_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s47_B : baseOK s47_T s47_R s47_E = true := by decide +kernel
theorem s47_L : LowN false s47_R s47_T 8 := lower_down s20_L

def s38_T : Nat := 0xa880a880a880a880
def s38_R : List Nat := [0, 1, 2, 3]
def s38_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
theorem s38_L : LowN false s38_R s38_T 5 := lower_down s11_L

def s39_T : Nat := 0xe888e888e888e888
def s39_R : List Nat := [0, 1, 2, 3]
def s39_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13)]
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
theorem s39_L : LowN false s39_R s39_T 5 := lower_down s12_L

def s37_T : Nat := 0xe8e8e8e8e8e8e8e8
def s37_R : List Nat := [0, 1, 2]
def s37_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
theorem s37_L : LowN false s37_R s37_T 4 := lower_down s10_L

def s44_T : Nat := 0xeae8eae8eae8eae8
def s44_R : List Nat := [0, 1, 2, 3]
def s44_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s44_B : baseOK s44_T s44_R s44_E = true := by decide +kernel
theorem s44_L : LowN false s44_R s44_T 5 := lower_down s17_L

def s52_T : Nat := 0xfee8fee8fee8fee8
def s52_R : List Nat := [0, 1, 2, 3]
def s52_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s52_B : baseOK s52_T s52_R s52_E = true := by decide +kernel
theorem s52_L : LowN false s52_R s52_T 7 := lower_down s25_L

def s40_T : Nat := 0xfeeafcc8feeafcc8
def s40_R : List Nat := [0, 1, 2, 3, 4]
def s40_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,2,10),(4,1,17)]
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
theorem s40_L : LowN false s40_R s40_T 7 := lower_down s13_L

def s53_T : Nat := 0xeaa8c080eaa8c080
def s53_R : List Nat := [0, 1, 2, 3, 4]
def s53_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,6,14),(4,3,19)]
theorem s53_B : baseOK s53_T s53_R s53_E = true := by decide +kernel
theorem s53_L : LowN false s53_R s53_T 7 := lower_down s26_L

def s50_T : Nat := 0xeaa8eaa8eaa8eaa8
def s50_R : List Nat := [0, 1, 2, 3]
def s50_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s50_B : baseOK s50_T s50_R s50_E = true := by decide +kernel
theorem s50_L : LowN false s50_R s50_T 6 := lower_down s23_L

def s48_T : Nat := 0xe880e880e880e880
def s48_R : List Nat := [0, 1, 2, 3]
def s48_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s48_B : baseOK s48_T s48_R s48_E = true := by decide +kernel
theorem s48_L : LowN false s48_R s48_T 7 := lower_down s21_L

def s27_T : Nat := 0xfee8eae8fec08080
def s27_R : List Nat := [0, 1, 2, 3, 4, 5]
def s27_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,17,25),(4,6,22),(5,3,35)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
theorem s27_S0 : SliceN false s27_R s27_T (0x5555555555555555,7,[1, 2, 4, 3, 5]) := mkSlice (w:=0) s27_B s28_B s28_L (by decide +kernel)
theorem s27_S1 : SliceN false s27_R s27_T (0xff00ff00ff00ff00,9,[4, 0, 5, 1, 2]) := mkSlice (w:=8) s27_B s49_B s49_L (by decide +kernel)
theorem s27_S2 : SliceN false s27_R s27_T (0xffff0000ffff0000,8,[3, 1, 2, 0, 5]) := mkSlice (w:=16) s27_B s51_B s51_L (by decide +kernel)
theorem s27_S3 : SliceN false s27_R s27_T (0xffffffff00000000,8,[0, 1, 2, 3, 4]) := mkSlice (w:=32) s27_B s51_B s51_L (by decide +kernel)
theorem s27_S4 : SliceN false s27_R s27_T (0x3333333333333333,6,[0, 3, 2, 4, 5]) := mkSlice (w:=0) s27_B s46_B s46_L (by decide +kernel)
theorem s27_S5 : SliceN false s27_R s27_T (0xcc00cc00cc00cc00,5,[4, 0, 2, 5]) := mkSlice (w:=10) s27_B s45_B s45_L (by decide +kernel)
theorem s27_S6 : SliceN false s27_R s27_T (0x3333000033330000,5,[3, 0, 2, 5]) := mkSlice (w:=16) s27_B s36_B s36_L (by decide +kernel)
theorem s27_S7 : SliceN false s27_R s27_T (0x3333333300000000,5,[0, 2, 3, 4]) := mkSlice (w:=32) s27_B s36_B s36_L (by decide +kernel)
theorem s27_S8 : SliceN false s27_R s27_T (0x2222222222222222,4,[3, 5, 2, 4]) := mkSlice (w:=1) s27_B s29_B s29_L (by decide +kernel)
theorem s27_S9 : SliceN false s27_R s27_T (0xff00ff00ff00ff,8,[1, 2, 0, 5, 4]) := mkSlice (w:=0) s27_B s47_B s47_L (by decide +kernel)
theorem s27_S10 : SliceN false s27_R s27_T (0x5500550055005500,5,[4, 1, 2, 5]) := mkSlice (w:=8) s27_B s36_B s36_L (by decide +kernel)
theorem s27_S11 : SliceN false s27_R s27_T (0xf0f0f0f0f0f0f0f,6,[0, 3, 1, 4, 5]) := mkSlice (w:=0) s27_B s46_B s46_L (by decide +kernel)
theorem s27_S12 : SliceN false s27_R s27_T (0x55555555,5,[4, 1, 2, 3]) := mkSlice (w:=0) s27_B s38_B s38_L (by decide +kernel)
theorem s27_S13 : SliceN false s27_R s27_T (0xf000f000f000f000,5,[4, 0, 1, 5]) := mkSlice (w:=12) s27_B s45_B s45_L (by decide +kernel)
theorem s27_S14 : SliceN false s27_R s27_T (0x5555555500000000,5,[1, 2, 3, 4]) := mkSlice (w:=32) s27_B s39_B s39_L (by decide +kernel)
theorem s27_S15 : SliceN false s27_R s27_T (0x5500550000000000,4,[1, 2, 4]) := mkSlice (w:=40) s27_B s37_B s37_L (by decide +kernel)
theorem s27_S16 : SliceN false s27_R s27_T (0xffff00000000,5,[0, 1, 2, 3]) := mkSlice (w:=32) s27_B s44_B s44_L (by decide +kernel)
theorem s27_S17 : SliceN false s27_R s27_T (0xffff000000000000,7,[0, 1, 2, 3]) := mkSlice (w:=48) s27_B s52_B s52_L (by decide +kernel)
theorem s27_S18 : SliceN false s27_R s27_T (0x5050505050505050,4,[1, 4, 3, 5]) := mkSlice (w:=4) s27_B s29_B s29_L (by decide +kernel)
theorem s27_S19 : SliceN false s27_R s27_T (0xcccccccccccccccc,7,[4, 2, 0, 5, 3]) := mkSlice (w:=2) s27_B s40_B s40_L (by decide +kernel)
theorem s27_S20 : SliceN false s27_R s27_T (0xffff0000ffff,8,[0, 5, 1, 2, 3]) := mkSlice (w:=0) s27_B s47_B s47_L (by decide +kernel)
theorem s27_S21 : SliceN false s27_R s27_T (0xf0f00000f0f0000,5,[3, 0, 1, 5]) := mkSlice (w:=16) s27_B s36_B s36_L (by decide +kernel)
theorem s27_S22 : SliceN false s27_R s27_T (0xcc00cc00cc00cc,5,[2, 0, 5, 4]) := mkSlice (w:=2) s27_B s44_B s44_L (by decide +kernel)
theorem s27_S23 : SliceN false s27_R s27_T (0xaaaaaaaaaaaaaaaa,7,[3, 5, 1, 2, 4]) := mkSlice (w:=1) s27_B s40_B s40_L (by decide +kernel)
theorem s27_S24 : SliceN false s27_R s27_T (0xf000f000f000f0,5,[1, 0, 5, 4]) := mkSlice (w:=4) s27_B s44_B s44_L (by decide +kernel)
theorem s27_S25 : SliceN false s27_R s27_T (0xaaaa0000aaaa,5,[5, 1, 2, 3]) := mkSlice (w:=1) s27_B s44_B s44_L (by decide +kernel)
theorem s27_S26 : SliceN false s27_R s27_T (0xcc000000cc,4,[0, 2, 5]) := mkSlice (w:=2) s27_B s37_B s37_L (by decide +kernel)
theorem s27_S27 : SliceN false s27_R s27_T (0xf0f0f0f00000000,5,[0, 1, 3, 4]) := mkSlice (w:=32) s27_B s36_B s36_L (by decide +kernel)
theorem s27_S28 : SliceN false s27_R s27_T (0xf0f0f0f0f0f0f0f0,7,[4, 1, 0, 5, 3]) := mkSlice (w:=4) s27_B s40_B s40_L (by decide +kernel)
theorem s27_S29 : SliceN false s27_R s27_T (0xffffffff,7,[4, 1, 2, 0, 3]) := mkSlice (w:=0) s27_B s53_B s53_L (by decide +kernel)
theorem s27_S30 : SliceN false s27_R s27_T (0xff00ff00,6,[4, 0, 1, 2]) := mkSlice (w:=8) s27_B s50_B s50_L (by decide +kernel)
theorem s27_S31 : SliceN false s27_R s27_T (0x55550000,4,[1, 2, 3]) := mkSlice (w:=16) s27_B s37_B s37_L (by decide +kernel)
theorem s27_S32 : SliceN false s27_R s27_T (0xaaaa0000aaaa0000,5,[3, 1, 2, 5]) := mkSlice (w:=17) s27_B s45_B s45_L (by decide +kernel)
theorem s27_S33 : SliceN false s27_R s27_T (0xa0a0a0a0a0a0a0a,4,[3, 5, 1, 4]) := mkSlice (w:=1) s27_B s29_B s29_L (by decide +kernel)
theorem s27_S34 : SliceN false s27_R s27_T (0xaa000000aa,4,[1, 2, 5]) := mkSlice (w:=1) s27_B s37_B s37_L (by decide +kernel)
theorem s27_S35 : SliceN false s27_R s27_T (0x3300330033003300,4,[0, 4, 2, 5]) := mkSlice (w:=8) s27_B s29_B s29_L (by decide +kernel)
theorem s27_S36 : SliceN false s27_R s27_T (0xf0000000f0,4,[0, 1, 5]) := mkSlice (w:=4) s27_B s37_B s37_L (by decide +kernel)
theorem s27_S37 : SliceN false s27_R s27_T (0xff000000ff00,5,[0, 5, 1, 2]) := mkSlice (w:=8) s27_B s39_B s39_L (by decide +kernel)
theorem s27_S38 : SliceN false s27_R s27_T (0xaa000000aa0000,4,[1, 2, 5]) := mkSlice (w:=17) s27_B s37_B s37_L (by decide +kernel)
theorem s27_S39 : SliceN false s27_R s27_T (0xf0000000f000,4,[0, 1, 5]) := mkSlice (w:=12) s27_B s37_B s37_L (by decide +kernel)
theorem s27_S40 : SliceN false s27_R s27_T (0x5555000000000000,4,[1, 2, 3]) := mkSlice (w:=48) s27_B s37_B s37_L (by decide +kernel)
theorem s27_S41 : SliceN false s27_R s27_T (0xcc000000cc00,4,[0, 2, 5]) := mkSlice (w:=10) s27_B s37_B s37_L (by decide +kernel)
theorem s27_S42 : SliceN false s27_R s27_T (0x4444444444444444,4,[2, 4, 3, 5]) := mkSlice (w:=2) s27_B s29_B s29_L (by decide +kernel)
theorem s27_S43 : SliceN false s27_R s27_T (0x3333000000000000,4,[0, 2, 3]) := mkSlice (w:=48) s27_B s37_B s37_L (by decide +kernel)
theorem s27_S44 : SliceN false s27_R s27_T (0xf0f0f0f0,4,[1, 4, 3, 0]) := mkSlice (w:=4) s27_B s29_B s29_L (by decide +kernel)
theorem s27_S45 : SliceN false s27_R s27_T (0xff000000ff,7,[0, 1, 2, 5]) := mkSlice (w:=0) s27_B s48_B s48_L (by decide +kernel)
theorem s27_S46 : SliceN false s27_R s27_T (0xf0f000000000000,4,[0, 1, 3]) := mkSlice (w:=48) s27_B s37_B s37_L (by decide +kernel)
theorem s27_S47 : SliceN false s27_R s27_T (0xcccccccc,4,[2, 4, 3, 0]) := mkSlice (w:=2) s27_B s29_B s29_L (by decide +kernel)
theorem s27_S48 : SliceN false s27_R s27_T (0xff00000000,4,[0, 1, 2]) := mkSlice (w:=32) s27_B s37_B s37_L (by decide +kernel)
def s27_zAt : Nat → SliceD
  | 0 => (0x5555555555555555,7,[1,2,4,3,5])
  | 1 => (0xff00ff00ff00ff00,9,[4,0,5,1,2])
  | 2 => (0xffff0000ffff0000,8,[3,1,2,0,5])
  | 3 => (0xffffffff00000000,8,[0,1,2,3,4])
  | 4 => (0x3333333333333333,6,[0,3,2,4,5])
  | 5 => (0xcc00cc00cc00cc00,5,[4,0,2,5])
  | 6 => (0x3333000033330000,5,[3,0,2,5])
  | 7 => (0x3333333300000000,5,[0,2,3,4])
  | 8 => (0x2222222222222222,4,[3,5,2,4])
  | 9 => (0xff00ff00ff00ff,8,[1,2,0,5,4])
  | 10 => (0x5500550055005500,5,[4,1,2,5])
  | 11 => (0xf0f0f0f0f0f0f0f,6,[0,3,1,4,5])
  | 12 => (0x55555555,5,[4,1,2,3])
  | 13 => (0xf000f000f000f000,5,[4,0,1,5])
  | 14 => (0x5555555500000000,5,[1,2,3,4])
  | 15 => (0x5500550000000000,4,[1,2,4])
  | 16 => (0xffff00000000,5,[0,1,2,3])
  | 17 => (0xffff000000000000,7,[0,1,2,3])
  | 18 => (0x5050505050505050,4,[1,4,3,5])
  | 19 => (0xcccccccccccccccc,7,[4,2,0,5,3])
  | 20 => (0xffff0000ffff,8,[0,5,1,2,3])
  | 21 => (0xf0f00000f0f0000,5,[3,0,1,5])
  | 22 => (0xcc00cc00cc00cc,5,[2,0,5,4])
  | 23 => (0xaaaaaaaaaaaaaaaa,7,[3,5,1,2,4])
  | 24 => (0xf000f000f000f0,5,[1,0,5,4])
  | 25 => (0xaaaa0000aaaa,5,[5,1,2,3])
  | 26 => (0xcc000000cc,4,[0,2,5])
  | 27 => (0xf0f0f0f00000000,5,[0,1,3,4])
  | 28 => (0xf0f0f0f0f0f0f0f0,7,[4,1,0,5,3])
  | 29 => (0xffffffff,7,[4,1,2,0,3])
  | 30 => (0xff00ff00,6,[4,0,1,2])
  | 31 => (0x55550000,4,[1,2,3])
  | 32 => (0xaaaa0000aaaa0000,5,[3,1,2,5])
  | 33 => (0xa0a0a0a0a0a0a0a,4,[3,5,1,4])
  | 34 => (0xaa000000aa,4,[1,2,5])
  | 35 => (0x3300330033003300,4,[0,4,2,5])
  | 36 => (0xf0000000f0,4,[0,1,5])
  | 37 => (0xff000000ff00,5,[0,5,1,2])
  | 38 => (0xaa000000aa0000,4,[1,2,5])
  | 39 => (0xf0000000f000,4,[0,1,5])
  | 40 => (0x5555000000000000,4,[1,2,3])
  | 41 => (0xcc000000cc00,4,[0,2,5])
  | 42 => (0x4444444444444444,4,[2,4,3,5])
  | 43 => (0x3333000000000000,4,[0,2,3])
  | 44 => (0xf0f0f0f0,4,[1,4,3,0])
  | 45 => (0xff000000ff,7,[0,1,2,5])
  | 46 => (0xf0f000000000000,4,[0,1,3])
  | 47 => (0xcccccccc,4,[2,4,3,0])
  | 48 => (0xff00000000,4,[0,1,2])
  | _ => (0,0,[])
theorem s27_Y : ∀ i < 49, SliceN false s27_R s27_T (s27_zAt i) := by
  intro i hi; interval_cases i
  · exact s27_S0
  · exact s27_S1
  · exact s27_S2
  · exact s27_S3
  · exact s27_S4
  · exact s27_S5
  · exact s27_S6
  · exact s27_S7
  · exact s27_S8
  · exact s27_S9
  · exact s27_S10
  · exact s27_S11
  · exact s27_S12
  · exact s27_S13
  · exact s27_S14
  · exact s27_S15
  · exact s27_S16
  · exact s27_S17
  · exact s27_S18
  · exact s27_S19
  · exact s27_S20
  · exact s27_S21
  · exact s27_S22
  · exact s27_S23
  · exact s27_S24
  · exact s27_S25
  · exact s27_S26
  · exact s27_S27
  · exact s27_S28
  · exact s27_S29
  · exact s27_S30
  · exact s27_S31
  · exact s27_S32
  · exact s27_S33
  · exact s27_S34
  · exact s27_S35
  · exact s27_S36
  · exact s27_S37
  · exact s27_S38
  · exact s27_S39
  · exact s27_S40
  · exact s27_S41
  · exact s27_S42
  · exact s27_S43
  · exact s27_S44
  · exact s27_S45
  · exact s27_S46
  · exact s27_S47
  · exact s27_S48
noncomputable def s27_cT : BTree (Nat × List (Nat × Nat × Nat)) := TN (TN (TN (TN (
  TL [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(2,[(1,1,2)])]) (
  TL [(42,[]),(9,[(0,2,3)]),(20,[(0,0,1)]),(30,[(1,1,3)]),(1,[(1,1,3)]),(9,[(0,0,1),(0,0,3)]),(9,[(0,0,1)]),(20,[(0,2,3)])])) (TN (
  TL [(28,[]),(29,[]),(9,[]),(1,[(0,1,3)]),(20,[]),(30,[]),(31,[]),(32,[])]) (
  TL [(17,[(1,0,2),(1,1,2)]),(46,[]),(30,[(0,2,3)]),(30,[(0,2,3),(1,2,3)]),(30,[(1,2,3)]),(47,[]),(20,[(0,0,1),(0,1,2)]),(45,[(0,0,3)])]))) (TN (TN (
  TL [(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(9,[(0,0,2)]),(20,[(0,0,2)])]) (
  TL [(23,[(1,1,3)]),(17,[(1,0,2)]),(45,[]),(19,[(1,2,3)]),(45,[(0,1,2)]),(1,[(1,1,4),(0,3,4)]),(19,[(1,1,3)]),(1,[(1,3,4),(0,3,4),(1,1,6)])])) (TN (
  TL [(1,[(0,3,4)]),(35,[]),(36,[]),(37,[]),(28,[(1,1,3)]),(38,[]),(39,[]),(40,[])]) (
  TL [(1,[(0,0,3),(1,5,1)]),(1,[(0,0,3)]),(1,[(0,0,3),(1,5,4)]),(1,[(1,0,3)]),(1,[(1,2,3)]),(1,[(0,3,4),(1,0,2)]),(45,[(0,1,2),(0,1,3)]),(9,[(0,1,3)])])))) (TN (TN (TN (
  TL [(7,[]),(3,[(1,1,2)]),(8,[]),(9,[(0,0,1),(0,5,2)]),(10,[]),(11,[]),(12,[]),(13,[])]) (
  TL [(29,[(0,1,2)]),(43,[]),(9,[(0,0,3)]),(20,[(0,1,2)]),(1,[(1,1,4),(0,5,3)]),(30,[(1,1,2)]),(44,[]),(17,[(1,0,1)])])) (TN (
  TL [(3,[(1,0,1)]),(23,[]),(33,[]),(9,[(0,0,2),(0,0,1)]),(0,[(0,0,1)]),(28,[(1,1,2)]),(3,[(1,0,2)]),(34,[])]) (
  TL [(17,[(1,0,3)]),(1,[(1,1,2)]),(28,[(1,2,3)]),(1,[(1,1,2),(0,5,3)]),(48,[]),(1,[(0,3,4),(1,5,0)]),(1,[(0,3,4),(1,2,5)]),(1,[(1,3,4)])]))) (TN (TN (
  TL [(21,[]),(22,[]),(19,[(1,1,2)]),(23,[(1,2,3)]),(24,[]),(25,[]),(26,[]),(27,[])]) (
  TL [(1,[(0,3,4),(1,1,5),(0,6,2)]),(1,[(1,3,4),(0,3,4)]),(1,[(0,0,1)]),(17,[(1,1,2)]),(1,[(1,0,1)]),(45,[(0,1,2),(0,0,1)]),(45,[(0,0,1)]),(1,[(1,0,1),(0,5,3)])])) (TN (
  TL [(20,[(0,0,3)]),(41,[]),(1,[(0,1,3),(1,5,0)]),(2,[(1,0,2)]),(1,[(0,1,3),(1,0,4)]),(1,[(1,0,2)]),(1,[(0,3,4),(1,5,1)]),(23,[(1,1,2)])]) (
  TL [(20,[(0,1,3)]),(1,[(1,0,4),(0,5,3)]),(17,[(1,1,3)]),(1,[(1,2,4),(0,5,3)]),(45,[(0,1,3)]),(1,[(1,0,2),(0,5,3)])]))))
noncomputable def s27_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s27_cT.get (0,[]) i
noncomputable def s27_cutAt (i : Nat) : CutV := mkCutF false s27_zAt (s27_cAt i)
noncomputable def s27_kwT : BTree KwD := TN (TN (TN (TN (TN (
  TL [(35,24,34,25,33,26),(22,24,20,26,18,28),(37,24,33,28,36,25),(26,20,24,22,18,28),(41,19,33,25,9,35),(38,21,6,37,36,7),(38,21,36,22,6,37),(7,24,6,25,3,28)]) (
  TL [(35,5,3,37,33,7),(7,44,6,41,5,38),(41,50,9,35,33,25),(35,6,50,7,19,38),(38,19,6,35,34,7),(35,13,33,7,3,41),(28,18,24,7,20,25),(25,14,9,26,24,7)])) (TN (
  TL [(25,6,24,7,9,22),(7,33,5,35,3,37),(22,13,6,25,20,7),(41,6,13,38,42,7),(41,6,42,7,13,38),(41,21,13,37,33,25),(37,3,5,35,33,7),(7,34,3,38,6,35)]) (
  TL [(35,21,49,7,3,37),(37,19,33,7,5,35),(35,6,3,38,50,7),(38,19,6,35,50,22),(41,6,9,38,44,7),(28,19,24,7,21,25),(26,21,19,25,24,7),(22,33,20,35,18,37)]))) (TN (TN (
  TL [(28,19,24,7,20,25),(38,21,52,22,6,37),(41,21,33,25,9,37),(38,21,6,37,36,22),(41,19,33,25,11,35),(41,6,11,38,40,7),(41,6,9,38,40,7),(37,42,36,41,33,38)]) (
  TL [(37,24,6,25,33,28),(35,24,6,25,33,26),(7,24,6,25,1,22),(22,9,16,7,6,25),(41,6,56,7,9,38),(35,6,34,7,33,22),(22,33,6,35,18,7),(7,34,1,22,6,35)])) (
  TL [(35,56,34,41,33,26),(7,56,6,41,21,26),(7,56,6,41,19,28),(41,50,40,35,33,26),(7,24,21,26,19,28),(38,19,34,22,6,35),(37,24,36,25,33,28),(38,24,36,26,34,28)]))) (TN (TN (TN (
  TL [(25,50,24,35,17,26),(35,6,34,7,3,38),(26,21,24,7,18,25),(35,5,33,7,3,37),(7,24,6,25,19,28),(25,50,17,26,24,35),(41,21,33,25,13,37),(41,6,13,38,40,7)]) (
  TL [(22,24,21,26,19,28),(28,19,24,22,20,25),(26,21,18,25,24,22),(26,21,24,22,18,25),(26,21,18,25,24,7),(26,33,18,41,24,35),(41,6,24,7,9,38),(35,21,33,22,3,37)])) (
  TL [(26,20,18,28,24,22),(41,6,44,7,11,38),(41,19,11,35,33,25),(41,52,33,25,44,37),(41,21,9,37,33,28),(22,24,52,26,50,28),(7,24,6,25,13,26),(35,13,33,7,3,37)])) (TN (TN (
  TL [(28,33,24,37,20,41),(37,11,5,41,33,7),(35,6,3,38,34,7),(7,50,6,35,3,22),(41,50,33,26,42,35),(7,34,6,35,5,38),(38,5,34,7,6,35),(35,6,5,38,34,7)]) (
  TL [(28,49,24,37,20,25),(38,5,6,37,36,7),(38,3,34,7,6,35),(28,18,24,22,20,25),(38,5,36,7,6,37),(7,24,14,25,5,26),(35,14,34,7,3,38),(22,33,20,35,50,37)])) (
  TL [(25,42,9,26,24,35),(7,24,6,25,11,28),(7,24,13,26,11,28),(28,11,24,22,13,25),(26,13,11,25,24,7),(7,50,3,22,6,35),(25,14,24,7,9,26),(28,11,24,7,12,25)])))) (TN (TN (TN (TN (
  TL [(22,11,19,7,6,25),(25,6,9,22,24,7),(7,24,6,25,5,26),(7,24,5,26,3,28),(7,24,3,28,6,25),(22,11,18,7,6,25),(28,18,24,22,20,26),(38,3,6,35,34,7)]) (
  TL [(25,6,11,22,24,7),(25,6,13,22,24,7),(41,18,33,25,9,35),(35,36,34,37,33,38),(37,34,36,35,33,38),(25,42,56,35,9,26),(35,24,33,26,34,25),(38,24,44,26,42,28)])) (TN (
  TL [(41,6,42,7,9,38),(41,21,9,37,33,25),(38,19,6,35,34,22),(7,24,5,26,19,28),(37,19,5,35,49,7),(7,50,6,35,19,22),(7,52,5,22,6,37),(41,52,44,37,33,28)]) (
  TL [(22,44,6,28,20,38)]))) (TN (TN (
  TL [(25,42,9,26,24,41),(37,19,49,7,5,35),(22,24,20,26,3,28),(22,24,5,26,3,28),(28,11,24,7,13,25),(26,13,11,25,24,22),(7,34,6,35,3,38),(41,50,42,35,33,26)]) (
  TL [(7,34,6,35,1,22),(22,33,18,7,6,35),(35,6,33,22,34,7),(37,56,36,41,33,28),(26,33,24,35,19,25),(26,14,24,22,42,28),(37,6,36,7,33,22),(28,14,24,22,44,26)])) (
  TL [(22,33,3,38,6,35),(35,6,33,22,3,38),(38,3,6,35,32,7),(35,24,50,25,33,26),(26,14,24,22,11,28),(25,44,9,28,24,37),(37,24,52,25,33,28),(28,14,24,22,13,26)]))) (TN (TN (TN (
  TL [(37,3,33,7,5,35),(7,36,6,37,5,38),(22,13,20,7,6,25),(25,52,17,28,24,37),(22,13,21,7,6,25),(41,19,9,35,33,25),(25,52,24,37,17,28),(37,6,36,7,5,38)]) (
  TL [(37,19,5,35,33,22),(22,24,19,28,21,26),(37,11,5,35,33,7),(7,24,11,28,13,26),(26,49,24,35,18,25),(7,24,13,26,6,25),(38,19,50,7,6,35),(35,24,33,26,6,25)])) (
  TL [(26,13,24,7,10,25),(22,42,50,38,6,26),(7,34,6,35,11,38),(37,11,33,7,5,35),(35,6,11,38,34,7),(7,24,6,25,21,26),(35,21,33,7,3,37),(41,50,33,26,40,35)])) (TN (TN (
  TL [(26,33,24,35,18,41),(41,6,9,38,42,7),(7,52,6,37,5,22),(41,52,33,28,44,37),(41,52,40,37,33,28),(37,6,5,38,36,7),(7,56,6,41,3,28),(41,52,33,28,40,37)]) (
  TL [(25,42,9,26,56,35),(22,33,52,35,18,37),(22,44,52,38,6,28),(38,3,42,7,14,35),(7,24,5,26,6,25),(26,13,10,25,24,7),(7,52,6,37,21,22),(38,21,52,7,6,37)])) (
  TL [(25,14,9,28,24,7),(38,19,34,7,6,35),(35,6,19,38,50,7),(38,21,36,7,6,37),(7,42,6,41,3,38),(7,42,3,38,6,25),(7,24,6,25,33,26),(38,33,34,7,6,35)]))))
noncomputable def s27_kwAt (i : Nat) : KwD := s27_kwT.get (0,0,0,0,0,0) i
noncomputable def s27_kcT : BTree (List Nat) := TN (TN (TN (TN (TN (
  TL [[0,1,2],[3,4,5],[7,8,9],[10,11,12],[7,13,9],[14,4,15],[10,16,17,18,19,4],[20,14,21]]) (
  TL [[0,156,21],[171,48,63],[165,173,120],[174,175,135],[0,102,16,143,156,176],[10,7,16,11,18,32],[32,4,15],[18,4,177]])) (
  TL [[10,19,50],[17,46,47,70,84,48],[7,14,27],[86,16,17,56,87,4],[86,88,9],[90,91,92],[93,16,17,18,94,4],[51,14,95]])) (TN (TN (
  TL [[53,54,55],[0,56,21],[47,34,57],[10,18,21],[58,3,59],[60,4,61],[7,31,30,24,32,29],[62,32,63]]) (
  TL [[139,46,64,185,186,13],[25,102,64,183,26,89],[140,89,9],[14,4,49]])) (
  TL [[129,26,9],[131,132,12],[129,133,50],[49,134,34],[10,88,135],[7,13,136],[10,26,137],[49,134,138]]))) (TN (TN (TN (
  TL [[7,30,31,32,24,4],[1,3,33,14,24,4],[3,34,35],[30,36,37],[7,32,27],[30,4,38],[39,13,40],[3,4,35]]) (
  TL [[140,13,184],[139,7,64,185,186,13],[7,30,182,32,187,4],[25,140,64,183,26,89],[14,34,49],[188,118,189],[190,191,61],[1,3,192,14,101,4]])) (
  TL [[107,108,109],[0,103,2],[110,111,112],[86,113,16,114,56,48],[14,4,74],[43,115,116],[51,13,9],[58,65,117]])) (TN (
  TL [[10,17,16,19,18,29],[17,46,47,70,29,14],[10,65,71],[72,73,21],[10,7,16,11,3,14],[19,1,3,74,29,14],[17,7,16,70,29,14],[10,17,46,19,65,70]]) (
  TL [[11,32,148],[85,48,149],[151,152,153],[87,154,155],[144,32,146],[79,4,61],[16,4,50],[114,48,149]])))) (TN (TN (TN (TN (
  TL [[7,14,21],[16,22,23],[1,3,6,14,24,4],[25,26,9],[10,3,27],[10,28,9],[10,26,9],[1,6,3,24,14,29]]) (
  TL [[3,4,177],[11,178,177],[179,4,15],[10,3,21],[10,7,17,11,180,178],[32,34,49],[181,16,182,3,19,4],[183,89,66]])) (
  TL [[25,79,31,3,19,4],[96,56,95],[97,98,99,100,18,32],[58,46,99,11,3,14],[25,51,99,11,3,14],[1,3,19,14,101,4],[0,102,16,103,56,48],[104,105,106]])) (TN (
  TL [[25,7,64,65,26,8],[25,7,31,65,19,24],[30,4,61],[7,24,61],[65,13,66],[47,22,67],[46,14,52],[68,69,52]]) (
  TL [[0,102,16,1,3,14],[139,140,141,65,26,13],[140,13,112],[142,100,18,102,16,32],[0,102,16,143,56,48],[144,145,146],[142,144,147,102,16,145],[114,56,87,48,91,4]]))) (TN (TN (TN (
  TL [[1,3,6,14,41,4],[1,24,35],[42,24,35],[43,44,45],[46,47,17,14,24,4],[49,14,34],[47,4,50],[51,14,52]]) (
  TL [[190,79,31,3,192,4],[77,193,194],[1,3,6,14,193,4],[77,14,52],[14,4,195],[79,4,196],[11,197,198],[199,13,200]])) (
  TL [[58,26,9],[7,119,120],[51,121,122],[58,123,122],[58,7,64,65,26,13],[10,51,64,65,26,13],[124,13,9],[128,11,24]])) (TN (
  TL [[10,17,20,19,75,76],[10,17,7,19,11,70],[25,65,12],[77,47,17,14,41,4],[78,79,80],[58,3,52],[81,82,83],[72,73,52]]) (
  TL [[157,114,56,113,16,48],[77,158,50],[159,85,56,160,16,48],[161,160,16,85,56,48],[78,64,66],[162,163,9],[165,166,167],[168,169,170]]))))
noncomputable def s27_kcAt (i : Nat) : List Nat := s27_kcT.get [] i
def s27_permAt : Nat → List Nat
  | 0 => []
  | 1 => [1]
  | _ => []
noncomputable def s27_t : FTabs := ⟨126, s27_cutAt, [(7,128),(25,33554432),(22,4194304),(35,0x800000000),(26,67108864),(37,0x2000000000),(28,0x10000000),(38,0x4000000000),(41,0x20000000000)], 201, s27_kwAt, 164, s27_kcAt, 2, s27_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_W : FTabsP false s27_R s27_T s27_t :=
  ⟨cutsGoodF s27_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s27_T (s27_kwAt j)) 201 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s27_kcAt j).all (fun e => Nat.blt e 201)) 164 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s27_T (s27_permAt j)) 2 0 = true) i (Nat.zero_le i) hi⟩
def s27_st4 (_ : Nat) : List Nat := []
theorem s27_I4 : LevelNF false s27_T 4 0 s27_st4 := by intro j hj; omega
noncomputable def s27_stT5 : BTree (Nat × Nat) := TN (
  TL [(0x6004007051068,0),(0x69004007051001,0),(0x600400706a051,0),(0x6b004007051001,0),(0x600406c007051,82),(0x600406d007051,0),(0x6e004003002001,111),(0x70004007050001,111)]) (
  TL [(0x71004007001055,111),(0x4072003002001,112),(0x71004007053001,6),(0x5200406c050073,111),(0x406c074050001,111)])
noncomputable def s27_st5 (i : Nat) : List Nat := getW swAt (s27_stT5.get (0,0) i)
noncomputable def s27_hT5 : BTree (List Nat) := TN (
  TL [[],[],[],[303183],[0,0x109c83803f4100],[],[30,4356613],[0,0xfb24280427a07,4358411]]) (
  TL [[0,0x10a042c0427a03],[30,4358405],[],[86047,4145411],[86047,4145409]])
noncomputable def s27_h5 (i : Nat) : List Nat := s27_hT5.get [] i
noncomputable def s27_chk5 (j : Nat) : Bool := stOKF false s27_T s27_t 4 0 s27_st4 (s27_st5 j) (s27_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C5_0 : sp s27_chk5 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C5_1 : sp s27_chk5 5 8 := span_ok (by decide +kernel)
theorem s27_C5 : sp s27_chk5 13 0 := (range_split s27_C5_0 s27_C5_1)
theorem s27_I5 : LevelNF false s27_T 5 13 s27_st5 := levelStepF s27_B s27_W s27_I4 s27_C5
noncomputable def s27_stT6 : BTree (Nat × Nat) := TN (TN (TN (
  TL [(0x33053002050001,24580),(0x4033068002050,335878),(0x4033002050001,335977),(0x17071004007001,82),(0x6004007051001,82),(0x4007076075001,454662),(0x77004007051001,82),(0x6004007051001,120)]) (
  TL [(0x4003002050001,454768),(0x4003002001055,454769),(0x4007003002001,454768),(0x72003002001055,16397),(0x79007053050001,6),(0x4007068053050,6),(0x4007053050001,107),(0xd007053050001,24580)])) (TN (
  TL [(0x4007074051001,6),(0x6004007051001,111),(0x400306a051002,6),(0x4003051002001,107),(0x6e004003002001,335878),(0xd003051002001,454660),(0x400305107b001,6),(0x4007068050055,6)]) (
  TL [(0x52071004007001,111),(0x406c003002073,454738),(0x6c074003002001,454660)]))) (TN (TN (
  TL [(0x6079007051001,82),(0x4003051068002,6),(0x4003051002001,105),(0x400705107a001,6),(0x4007053050001,6),(0x400705105f001,6),(0x4007051053001,6),(0x400701c051001,335878)]) (
  TL [(0x71004007058001,335878),(0x4003053002001,24689),(0x600406c050073,82),(0x401c050001073,454738),(0x406c074050001,335878),(0x406c007050001,454738),(0x407401c050001,111),(0x600407c050001,82)])) (
  TL [(0x4007050001055,105),(0x400706a050055,6),(0x406c007050055,335878),(0x406d007050055,6),(0x70004007050001,335878),(0x71004007001055,335878),(0xd007050001055,454660),(0x4072050001055,6)]))
noncomputable def s27_st6 (i : Nat) : List Nat := getW swAt (s27_stT6.get (0,0) i)
noncomputable def s27_hT6 : BTree (List Nat) := TN (TN (TN (
  TL [[323599],[79,4272645],[323640],[28703,4098188],[0x4f015009],[61449],[0x4f04a015],[0xb009015,4196488]]) (
  TL [[18,0xfb04283a9ea09,0x10924383a9fa0b,4339985],[38,0xea8282c3a9ea04],[18,0xfb24403a9f906,61479185],[30,0x10a042c3aa1a04],[0x4a009064],[0x4a04f009,61442560],[0x6404f04a,61454853],[0,0x10ce8303aa2a08]])) (TN (
  TL [[0x4a00b04f,61463041],[36938,0x100222003f40c5,0xfaa22c042708a,4356236],[176137,61450754],[0x1e02604f00f04a,61454854],[0x1002003006005001,11,0xea7a8500427a06],[30,0x10924280427a07,0x108e4443a9ea0c],[16393,4343950],[0x4a04f009,61442560]]) (
  TL [[0x4a00701f,0x4f1e4203aa0883,4098189],[86047,0xea8e41803f4104],[86047,0xea9241803f4102]]))) (TN (TN (
  TL [[0x701a009064],[131081,61442562],[131081,61446662],[0x4a00b009,0xea668203a98a00],[0x4a04f009],[0x4a00900b,61450752],[0x4a00b04f,0xea6e8203a98a00],[9,0xfd041c3a9ca01,4354580]]) (
  TL [[0x1501a007,61483274],[0x1e00900f,61483527],[0x1a01f00b,0xea8e73803f40c4],[0x1a015007,0xea8e81c03f4104],[24602,0x10a041403f4101,61491732],[0x1500701f,0x109c4103aa3901,61491469],[0x1a03701501f04a,0xfd02083aa4981],[106507,4114894]])) (
  TL [[0x4a04f009,61446657],[36929,61450752],[0,0xfd04043a9ca00,0x109c850042810e],[45077,61463040],[36871,0xfb24300427a08,61471252],[28698,0xea828500427a03],[0,0xea7e80c0427a01,0x10a04443aa0a0c],[303113,0x10a023803ea9c6]]))
noncomputable def s27_h6 (i : Nat) : List Nat := s27_hT6.get [] i
noncomputable def s27_chk6 (j : Nat) : Bool := stOKF false s27_T s27_t 5 13 s27_st5 (s27_st6 j) (s27_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C6_0 : sp s27_chk6 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C6_1 : sp s27_chk6 8 8 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C6_2 : sp s27_chk6 8 16 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C6_3 : sp s27_chk6 8 24 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C6_4 : sp s27_chk6 8 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C6_5 : sp s27_chk6 8 40 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C6_6 : sp s27_chk6 3 48 := span_ok (by decide +kernel)
theorem s27_C6 : sp s27_chk6 51 0 := (range_split s27_C6_0 (range_split s27_C6_1 (range_split s27_C6_2 (range_split s27_C6_3 (range_split s27_C6_4 (range_split s27_C6_5 s27_C6_6))))))
theorem s27_I6 : LevelNF false s27_T 6 51 s27_st6 := levelStepF s27_B s27_W s27_I5 s27_C6
noncomputable def s27_stT7 : BTree (Nat × Nat) := TN (TN (TN (TN (TN (
  TL [(0x400a07d050001,335878),(0x400307e002001,335878),(0x400303105d001,335878),(0x7f003031002001,24580),(0x400300c080001,335878),(0x4003081002001,335878),(0x4033002050001,0x78052006),(0x33058002050001,0x52006004)]) (
  TL [(0x7401c003002001,454660),(0x407c003002001,335878),(0xd072003002001,335876)])) (
  TL [(0x6d007003002055,24580),(0x4007003002001,0x52006070),(0x7003002001055,0x6f00400d),(0x72003002001055,24580),(0x70004003002001,111),(0x4007088050001,335878),(0x89004007050001,82),(0x6004007050001,138)])) (TN (
  TL [(0x4007050001055,335991),(0x77004007050001,82),(0x4003051002001,491526),(0x4007050001055,491526),(0x4007051001055,335878),(0x79003051002001,335878),(0x305100207a001,24580),(0x4007051050001,335878)]) (
  TL [(0x4007068050001,335878),(0x6004007068050,82),(0x3068091002050,0x52006004),(0x69004007050001,82),(0x4007050001092,335878),(0x4007074050001,532486),(0x4007093050001,335878),(0x4007094050001,335878)]))) (TN (TN (
  TL [(0x3068002050035,0x52006004),(0x3002050001035,0x52069004),(0x3086002050001,0x52006004),(0x4007087050001,335878),(0x6004087050001,82),(0x400d007050001,335895),(0x6014007050001,82),(0x71004003002001,335895)]) (
  TL [(0x4007053050001,6),(0xd007058050001,0x52006004),(0x5308c002050001,0x6004003),(0x3068053002050,24580),(0x3053002050001,438276),(0x3053002050001,0x600400d),(0x4003058002001,0x52006071),(0x4007058050001,335878)])) (TN (
  TL [(0x3068002050055,24580),(0x3002050001055,430084),(0x705007a001055,24580),(0x705f050001055,24580),(0x701c050001055,0x52006004),(0x7074050001055,24580),(0xd007050001055,0x52006004),(0x4007050001055,454662)]) (
  TL [(0x4007074050001,454662),(0xb004007050001,335878),(0x71004007050001,335878),(0x6071004007001,82),(0x6004007050001,149),(0x400d007050001,454738),(0x96004007050001,335878),(0x4007050001097,335878)])))) (TN (TN (TN (
  TL [(0x3300205007a001,0x52006004),(0x4033002050001,0x82052006),(0x3300205f050001,0x52006004),(0x4003031083001,335878),(0x4003084002001,0x82052006),(0x4007084050001,335878),(0x53002050001035,0x6004003),(0x3085002050001,0x52006004)]) (
  TL [(0x79007058050001,335878),(0x3053002050001,24697),(0x6004007058001,532562),(0x7053002050001,24580),(0x4007058050073,335878),(0x400708b050001,335878),(0x7058053050001,24580),(0x4007053050001,335878)])) (TN (
  TL [(0x3053002050001,24580),(0x4007051002001,335878),(0x6004007051001,82),(0x305100205f001,24580),(0x3051053002001,24580),(0xd003051002001,0x52006004),(0x4003051002001,454662),(0x79007050001055,335878)]) (
  TL [(0x400706a050001,335878),(0x4040050001073,335878),(0x401c050001073,335878),(0x4007050001073,0x6f052006),(0x406c007050001,335878),(0x407401c050001,335878),(0x400701c050001,454738),(0x406d007050001,335878)]))) (TN (TN (
  TL [(0xd087003002001,335876),(0x4007076075001,335878),(0x4003075080001,335878),(0x4003051002001,335878),(0x76003075002001,0x6f006004),(0x4007080001055,335878),(0x7076002001055,0x6f006004),(0x4003051002001,335991)]) (
  TL [(0x7003053002001,24580),(0x400708d050001,335878),(0x8e006079007001,82),(0x79007050001073,335878),(0x79007074050001,335878),(0x400708f050001,335878),(0x600400708f050,82),(0x6004007050001,144)])) (TN (
  TL [(0x306a002050055,24580),(0x4003002050001,0x52006070),(0x4003002001055,0x52006071),(0x3002050001055,0x6f00400d),(0x307b050001055,24580),(0x700306a002055,24580),(0x6c007003002055,0x52006004),(0x1c003002001055,0x6004074)]) (
  TL [(0x4007072050001,335878),(0x6004072050001,82),(0x6098007050001,82),(0x71004003002001,454738),(0x406c003002073,335878),(0x1c003002001073,0x6f052004),(0x6c074003002001,0x52006004),(0x6c007003002001,0x6f052004)]))))
noncomputable def s27_st7 (i : Nat) : List Nat := getW swAt (s27_stT7.get (0,0) i)
noncomputable def s27_hT7 : BTree (List Nat) := TN (TN (TN (TN (TN (
  TL [[0x1901a00601100b],[0x1001006003005011,0x100400200c00e019,18],[0x1011027006005001,0x1d01e01c010],[0x101001c02701d00f,30],[0x1d00b005007],[0x100601e00500101a,0x400f00300200c],[0x5400f01102d],[110637,61442325]]) (
  TL [[0x1a03301501f,0xfd020c3aca982,61630726],[0x100600501a00b001,0x400f00c00e01d,0xfb27503ac7906],[0x101900701e00301f,0x12037033,0x4f204183abb885]])) (
  TL [[0x1e03000b00f015,61552902],[0x101300d010006007,36902,0xfb204c3ab4907,61581851],[77842,0xeada4343abaa04,61585688],[0x101c00b05c01e004,0xf020009,0xfce60803fa981,0xeade42c03ea9c8,61585556],[221202,0xeaea5143ab8845,0x4ed422003ec007,0x4eea22c03ed80a],[0x100501500b006009,0x4a00701f01a,4106447],[0xb009015007005,4106313],[0xb009015007005,4106313]])) (TN (
  TL [[0x6400701504a,61467137],[0x6404a015007,0x4ed622c03eb009],[0x101500b00102d009,131087,0x10020383a9fa07],[0xb009015,61471233],[0x4f04a064015,0x10026503a9ea04],[0x1005020006063009,0x701f00204700d,61475335],[0x2004a00b009,0xea8a8283aa1a00,61487628],[0x100601a04a064009,28703,0xea8282003ec980,0xfb402c3aa390a,0xea9243803ed00e,4116625]]) (
  TL [[0x101a00900b007005,6,0xfb200c03ea802,0xfaa02c3aaf905,61491470],[0x32009007005,0xfb201803ea805,0xfaa1243abd888],[155653,0x104c81803fea01,0xfb28243a9a207,61446670],[0x32009007005,0xfb200803ea801,0xfaa1243ab0884],[0x7006005009015,61458945],[0x100501503500b009,0x1a04a007,0xfb433c03ec980],[0x103500b015006009,0x4a00500701f01a,0xfb433c03ec980],[0x100b00901f006005,0x701a019]]))) (TN (TN (
  TL [[155653,0xea6880403fea00,0x104c8303a99a03,4114958],[0x38026005,0xea6c80803fea01,0xfb28483a9aa03],[0x101a006012005011,16],[0x100b01f04a006007,106501,4106242],[0xb03704a01f007,0x4ec023003ea801],[0x4a01f007,0x4ec04343a9ba07],[0x4a01a007],[0x104a003055019007,69645,0xfa22483a9ba06]]) (
  TL [[0x6400b04a00904f,0xfaa0083abd9c1,0xfaa01003ec803,0xea9a71403ed145,0xeafa62c3abc987,0xfaa03403ea84c,61601870],[0x901f00701a00b,0xeafe4443ac0a09],[36953,0xea6483403e9100,0xea6284c03eca0f],[0x102702600b049009,32,0xeaf68203aa1a01],[0x103001e04900f04a,0x6304f026,0xeafa8303aaba07],[0x1e026009,0xeafe8383ac1a0a,4405779],[0x100500b00702d00c,30,0xeb064443ac0a08],[0x101a00701b005009,45062,61491470]])) (TN (
  TL [[0x102702600b049009,32,0xeabe8303aa1a00],[0x101402600b049009,32,0xeac283c3aa2a01],[0xb04a04f009,0xea8e8083aa4a01,0xeac28383aafa06],[0x4a00b006009041,0xeac681c3aa5a01],[0x9007015,0xfac8083aa7a01,0xeaca82003f4103,0x109c86c0428118],[0x100b00606404a015,36943,0xeaa280403ed1c1,0xeace81c13b5a05,4358355],[0x900701a015,0xead280c0427a01,0xeada86c3ab5a0e],[0x3704a009,0xeaa68040400801,0x109c24003f40c2,0xeade44403ea891,61565074]]) (
  TL [[0x1a01504a01f009,0xeb1a44003f4081],[0x100600500701a00b,36943,0xfb27503ac790c],[0x100b01504a01a007,127031,61606272],[0x3704a01f01a,0x10ea50803eb842,0xead61103a9b983,0xeb2273803e880d],[0x4a01f01a009],[28703,0xeada21003ec982,0x4f204383ac8a07],[0x101a00500600900b,31],[0x6005009015007]])))) (TN (TN (TN (
  TL [[323600,0xea6a82c3a99a00,4272657],[0x3501202d,4272395],[0x6011010],[0x1011027006005001,0x1d013012010],[0x100c04900502d011,4,4280840],[0x100601501f05801a,0x904f005,4280778],[0x2600f059009,0xea628103a99202,4114963],[0x602600c005,0xfb2838041320c]]) (
  TL [[0xb005009007058,0xfaa02c03ea8c2,61589774],[0x106300b04a059009,32,61590028],[28681,0xfb231803ec8c1,0xfb222803ec889,0xfb22343a9c90a,4114574],[0x6400b04a066009],[0x1a00b009007005,0xfb272803ea988,0xfaa33c03ea88e,4106448],[0x101f01a00b005006,0x904f007,0xfb272803ea988,0xfaa34003ea8cf],[36875,0xfb271803ea8c3,0xfaa03c03ec98e,0xfaa04403ec810],[0x101a00504a04f009,126982,61458950]])) (TN (
  TL [[0x102702600b049009,32,61491724],[0x66005041009,61495562],[0x4a06404f009015,0xea7e61003ec940,0x4ede31403ed005,0x100201c03ec846,0xfb20243aa6888,0xeaa222c3aa784a,0xeaa6638042780c],[0x104904a00400b009,79,0xea968303aaaa00],[0x102000904900b00f,0x102603004a04f066,159774,0xea9a8203aa1a01,61520398],[0x901e01300c,0xeab28380427a08,61528603],[0x101200402004a009,30,0xeaba4283aa9a07,0xeabc444040080e,61528210],[0x100600504a009064,31,61475329]]) (
  TL [[0x102000900b006005,28698,61544709],[0x1506401a006,0xfaa71803ea9c1],[0x101f00b00600701a,225301,0xfaa00803ea9c1,0xfaa71803f40c5,0xfaa62c3ac2a07,0xeb0e75003ea98d],[0x1a015007,0xeb0e44c03f4105,4106517],[0x101a00700501f00b,0x904f006,0xeaca3143ac2901,0xeb167503ac48ce],[0x100703701a01f04a,24585,0xfd02083ac4981,0xeb1a8500428085],[0x1a04a01501f007,0xeb0e2083ac5981,0xeb1a4400427084],[0x100900504f00600b,0x701f01a,61552901]]))) (TN (TN (
  TL [[0x101900701300301f,0x104a01203700d033,92,20644102],[0xd001041015,0xea766503a9c906],[0x1010006005001009,0x4903301d],[0x1006015005001009,0x104900301300200c,32,61458951],[131081,0xfce4303a9da08,0xfce45403f3911,4172056],[0x7010005009015,61458945],[61449,0xfce4603a9da01],[0x102d00704900104a,0x100d030019015041,12355,61467143]]) (
  TL [[0x100900b01c00f04f,0x2701e026030020,61491463],[0x900701a005],[0x4a007037],[0x100701f005037006,36964,0xfaa71803ea9c1],[0x100b037064009006,0x701f005],[0x101a00900700501f,6],[0x900701f005],[0x900701f005]])) (TN (
  TL [[0x102601200b049009,176167,0xeac68303aaaa00],[0x102601300d007005,36878,0xead28343aaca0a,61573659],[0x100d00900700c001,15,0xead68343aaca04,61577755],[18,0xeae28103aada01,0xfb04443ab9a0f,0x10924543ab6a12,4339992],[67411977,0xeaba8040400801,4343956],[0x100b02b00900f041,0x2701e012030,61544711],[0,0xeaca41c03f4102,0x109c86c0429915],[0xa01e00605c,0x10a682403eb203,4358413]]) (
  TL [[0x101501f009006007,0x1a00500b,0xfaa21403ea802],[0x3701f009007,0xeade21003ea801,20742284],[0x901a007],[0x101e05504a019007,155651,0xeb228183ab9884,4098067],[0x1a02b00b01c01f,0xeb0a41803f40c5,61643220],[0x1a015007,0xeb2682403f4105,61618445],[0x601a02800b00f,0x10a641803f4102,0xeb2a86c3ac4907],[0x1500701f,0x109c4143ac9902,0xeb2a4503ac5907]]))))
noncomputable def s27_h7 (i : Nat) : List Nat := s27_hT7.get [] i
noncomputable def s27_chk7 (j : Nat) : Bool := stOKF false s27_T s27_t 6 51 s27_st6 (s27_st7 j) (s27_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C7_0 : sp s27_chk7 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C7_1 : sp s27_chk7 8 8 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C7_2 : sp s27_chk7 8 16 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C7_3 : sp s27_chk7 8 24 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C7_4 : sp s27_chk7 8 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C7_5 : sp s27_chk7 8 40 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C7_6 : sp s27_chk7 8 48 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C7_7 : sp s27_chk7 8 56 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C7_8 : sp s27_chk7 8 64 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C7_9 : sp s27_chk7 8 72 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C7_10 : sp s27_chk7 8 80 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C7_11 : sp s27_chk7 8 88 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C7_12 : sp s27_chk7 8 96 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C7_13 : sp s27_chk7 8 104 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C7_14 : sp s27_chk7 8 112 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C7_15 : sp s27_chk7 8 120 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C7_16 : sp s27_chk7 3 128 := span_ok (by decide +kernel)
theorem s27_C7 : sp s27_chk7 131 0 := (range_split s27_C7_0 (range_split s27_C7_1 (range_split s27_C7_2 (range_split s27_C7_3 (range_split s27_C7_4 (range_split s27_C7_5 (range_split s27_C7_6 (range_split s27_C7_7 (range_split s27_C7_8 (range_split s27_C7_9 (range_split s27_C7_10 (range_split s27_C7_11 (range_split s27_C7_12 (range_split s27_C7_13 (range_split s27_C7_14 (range_split s27_C7_15 s27_C7_16))))))))))))))))
theorem s27_I7 : LevelNF false s27_T 7 131 s27_st7 := levelStepF s27_B s27_W s27_I6 s27_C7
noncomputable def s27_stT8 : BTree (Nat × Nat) := TN (TN (TN (TN (TN (
  TL [(0x7003002001099,0x52006004),(0x400307d002001,0x9a052006),(0xa00307d002001,0x52006004),(0x400307d002001,0x78052006),(0x4027002050001,335878),(0x600409b002001,82),(0x300c050001005,0x52006004),(0x309c002001005,0x52006004)]) (
  TL [(0x3053002050001,0x52006004),(0x3053002050001,24580),(0x3058002050001,0x5200600400d),(0x3058002050001,0x52006004),(0x7003058002001,0x52006004),(0x4003058002001,0xb8052006),(0x4003053002001,6),(0x308d002050001,0x52006004)])) (TN (
  TL [(0x40070500010af,335878),(0x6004007050001,335895),(0x40030b0050001,335878),(0xd003002050001,0x52017004),(0x14003002050001,335878),(0x70030020b0001,0x52006004),(0x7087003002001,0x52006004),(0x4087003002001,335878)]) (
  TL [(0x4007003002001,610310),(0xd007003002001,0x6f052004),(0x4007003002001,0x52006096),(0x7003002001097,0x52006004),(0x700300207b001,0x52006004),(0x7072003002001,0x52006004),(0x4072003002001,335878),(0x98007003002001,335878)]))) (TN (TN (
  TL [(0x300c05f050001,0x52006004),(0x305e002050001,24580),(0x30a700205d001,0x52006004),(0x305e002030001,24580),(0xf00300205d001,0x52006004),(0x40a8003002001,6),(0x305e02a002001,24580),(0x400305e002001,692230)]) (
  TL [(0x4007074050001,335878),(0x400d007050001,335878),(0x40bb007050001,335878),(0xbc004007050001,335878),(0x6004007050001,454738),(0x3016002050001,0x52006004),(0x409d002050001,335878),(0x3094002050001,0x52006004)])) (
  TL [(0x4007050001055,335878),(0x205f050001055,0x6004003),(0x3002050001055,0x5200600400d),(0x3002050001055,0x6f006004),(0x300205f001055,0x6004007),(0x1c003002001055,0x52006004007),(0x74003002001055,0x6004007),(0x7003002001055,0x5200600400d)]))) (TN (TN (TN (
  TL [(0x40030a0002001,335878),(0x40030a1002001,335878),(0x40030a2002001,335878),(0xa3004003002001,335878),(0x4003002001005,0x520060a4),(0x4003002001005,610310),(0xa5004003002001,335878),(0x400307b001005,335878)]) (
  TL [(0x6004007050001,336014),(0x3068002050001,0x52006004),(0x4003068002050,335878),(0x4003002050001,335977),(0x400705007a001,335878),(0x6004003068002,82),(0x3002050001092,0x52006004),(0x6004007050001,532562)])) (TN (
  TL [(0x3075002001055,0x6f006004),(0x4003002080001,335878),(0x400305e002001,6),(0x3002050001055,0x52077004),(0x7003002001055,0x52077004),(0x4003002050001,335991),(0x4007003002001,335991),(0x3002050001055,0x78006004)]) (
  TL [(0xb004003002001,454738),(0x40030020c5001,335878),(0xd00300207b001,335876),(0x40030020c6001,335878),(0xc700300207b001,0x52006004)]))) (TN (TN (
  TL [(0xa00300207b001,0x52006004),(0x9800300c002001,335878),(0x4003031002001,0x78052006),(0x4033002050001,335878),(0x3300300205f001,0x52006004),(0x4003031002001,0xa9052006),(0x3002050001035,0x78052006004),(0x3084002050001,0x52006004)]) (
  TL [(0xd003002050001,0x6f052004),(0x4003002050001,0x52006096),(0x3002050001097,0x52006004),(0x400307b050001,335878),(0x98003002050001,335878),(0x40003002001073,0x52006004),(0x1c003002001073,0x52006004),(0x7003002001073,0x6f052006004)])) (
  TL [(0xd003002001055,454660),(0x300207b001055,24580),(0x6004007050001,491602),(0x70030020b2001,0x52006004),(0x7088003002001,0x52006004),(0x4088003002001,335878),(0xb70030020b2001,0x52006004),(0x4003002050001,336009)])))) (TN (TN (TN (TN (
  TL [(0x305e002001005,24580),(0x4003058002005,335878),(0x7003050001005,0x52006004),(0x4007050001005,335878),(0x9d003002001005,0x52006004),(0x4003094002005,335878),(0x9e003002001005,0x52006004),(0x309f002001005,0x52006004)]) (
  TL [(0x40070500b9001,335878),(0x6079003002001,336014),(0x79007002050001,335878),(0x6079007050001,82),(0x308f002050001,0x52006004),(0x400308f002050,335878),(0x4003002050001,589830),(0x40070500ba001,335878)])) (TN (
  TL [(0xd007003002001,0x52017004),(0x14007003002001,335878),(0xb10030020b0001,0x52006004),(0xd0030020b0001,335876),(0x76003075002001,0x52006004),(0x4003075002001,335991),(0x7076002001055,0x52006004),(0x3002080001055,0x52006004)]) (
  TL [(0xbe00300205f001,0x52006004),(0x40030020bf001,335878),(0xc000300205f001,0x52006004),(0x40c1003002001,335878),(0xbd00306a002001,0x52006004),(0x40030020c2001,335878),(0xc3004003002001,335878),(0x40030020c4001,335878)]))) (TN (TN (
  TL [(0xaa00305e002001,24580),(0x400a0030020ab,335878),(0x400300c083001,335878),(0x40030ac002001,335878),(0x400300c002001,0x520060a4),(0x400300c002001,610310),(0x400300c002001,0x520060ad),(0x40030ae002001,335878)]) (
  TL [(0x409e002050001,335878),(0x306a002050001,0x52006004),(0x40bd002050001,335878),(0x30020500010ab,0x52006004),(0x4003002050001,0x5200600b),(0x4003002050001,0x52006071),(0x71004003002001,335878),(0x4003002050001,610310)])) (
  TL [(0x7003002001055,0x6f006004),(0x40030b3002001,335878),(0xb4003002001055,0x52006004),(0x40030b5002001,335878),(0x4003094002055,335878),(0xb6003002001055,0x52006004),(0x400306a002055,6),(0x70004003002001,335878)]))) (TN (TN (TN (
  TL [(0x30a6002001005,0x52006004),(0x98003002001005,335878),(0xa003031002001,0x52006004),(0x300205d001035,0x52006004),(0x305e002001035,24580),(0xa003075002001,0x52006004),(0x400300c002001,335991),(0x300205f001055,0x600400a)]) (
  TL [(0x3002050001073,0x52006004),(0x74003002050001,0x52006004),(0x4007030050001,335878),(0x400703d050001,335878),(0x400705f050001,335878),(0x4007050001073,335878),(0x4007040050001,335878),(0x400701c050001,335878)])) (
  TL [(0x7003002001055,0x78006004),(0x30020b2001055,24580),(0x3051002001055,0x52006004),(0x3051002050001,0x52006004),(0x4003051002001,335878),(0x3002050001055,0x52006079),(0x205007a001055,0x6004003),(0x7002050001055,0x52006004)])) (TN (TN (
  TL [(0x4003084002001,335878),(0x58002050001035,0x52006004003),(0x205007a001035,0x52006004003),(0x3002050001035,0x82052006004),(0x4007050001035,335878),(0x205f050001035,0x52006004003),(0x4003086002001,335878),(0x3002083001035,0x52006004)]) (
  TL [(0x7003094002001,0x52006004),(0x700306a002001,0x52006004),(0x6c007003002001,0x52006004),(0x7401c003002001,0x52006004),(0x701c003002001,0x6f052004),(0x6d007003002001,0x52006004),(0x7074003002001,0x6f006004),(0x4007003002001,0x5200600b)])) (
  TL [(0x4003002050001,565254),(0x4007050001099,335878),(0x3058002050001,0x52006079),(0x4003058002001,0x82052006),(0x7058002050001,0x52006004),(0x4007058050001,335878),(0x5808c002050001,0x52006004003),(0x58053002050001,0x6004003)]))))
noncomputable def s27_st8 (i : Nat) : List Nat := getW swAt (s27_stT8.get (0,0) i)
noncomputable def s27_hT8 : BTree (List Nat) := TN (TN (TN (TN (TN (
  TL [[0x1008006009007005,0xd00c00b00100a],[0x100601100e00100f,0x14013012009],[0x100e01101b01901c,0x100d01d00b00100f,0x1f00601a01e,0x4e264243a98908,0x4e2a460138a10e],[0x102001100100600f,0xe01401301201c],[0x1021010009007005,0x1600b01d,61444481],[0x100f009007005001,0x1d02100d010],[0x100900700600b005,0x2c00d01a02b01c,61444611],[0x101e00601a02d001,0x102001902e00500e,0x701801700b02a,0x4e2880803ea9c2,0x1e354138f203,18901]]) (
  TL [[0x1020006005049009,0x100e00f02702601c,0x701f00c010,0x4f048303ab3a08,61766158],[0x105902004a00b009,0x102603001c00f049,159774,0xea9a1103aeb9c2,0xfb451c03ea805,0xeb866243ac49c7,0xfaa53003ed14b,0xeb907303ae398c,0xfb453c3ae8a0c,0xebb61503aec991],[0x103f00500c00b007,0x901f01e,0xeba68403aeea0b,61790489],[0x103f00900700e005,0xb00600c,0xeb024543aefa0e],[0x100e00700501c01b,0x101f00601a010009,0x1e03004f,0xebbe42013c0903,0xebc2444138a10e,4114456],[0x1040005006007009,0x101a01101b02d020,0x1e03000e022013,0x4e2644413c2906],[0x101e02601c02200f,39,0xebc25183ac0846],[0x100b00900700e005,0x600c03f01c,61807118]])) (TN (
  TL [[0x101a04a01500701f,225289,0xfaa51813ad1c1],[0x101a00b04a01f007,55,0xeaae23403ea801,0xeab623c3aac90d,61532432],[0x101c019009007005,0x101000300b05e02a,33,20646034],[0x101e04a048019007,0x1205d00d055,0x4ec442c3aafa09,0x4ec24403aada0d,20650260],[0x101c04700c019007,0x1404a00b,0xeaba82c13b2208],[0x101f00900701c005,0x600800b027],[0x101c01f007008006,0x100904f01a005019,92,0xeaae41c03ea803],[0x101c01901f007008,0x1800103703305c,0xeab241803ea802,61540498]]) (
  TL [[0x101101d00a00901a,0x1801305c01f,61917446],[0x101e03301200801f,0x26013019007,0xeb6a21403ec983,0xec6a4543b0d907],[0x100f01a00b00d006,0x100c01000e00501d,0x901f00a01101e,61925639],[0x1008001007006015,0x100901000e00500a,0xf04300d030,61929741],[0x101c01f007009005,0x600800b011,4106374],[0x101501f008007006,0x100901a00501901c,10,0xfaa21803ea803,61933831],[0x101900a01f007008,0x901c001037033,0xeb6e21403ea802,0xec6a2483b11906],[0x101900a00800701a,0x5300901101d,0x4f3a4443b12906]]))) (TN (TN (
  TL [[0x102e00902900b005,0x7046006,20548110],[0x101f00b01a009006,0x104901c02b00f04a,0x1602701e026,0x4e6471c03e8947,0xfa253c1399189],[0x100d00500c01d010,0x101f00200b02b00e,0x7030012026019,18901],[0x101a02600f01f006,48],[0x101c00d00c01d010,0x104402801e00500b,0x9007012],[0x101c01601000600f,0x1a02201e],[0x102a00f01e01a006,319519,4151631],[0x102902201200900f,0x101c02600602704f,0x1e01a050,20586634]]) (
  TL [[0x104a01f01a006009,90191,0x4ede20403ec940,0xec1e60403ec941,0xfb45183acd885,0xebd26203afe986,0x4f1c33c3afd98a,0xec226503b058d0],[0x104a00601f00701a,36919,0xec266083ae9940,0xeb3a1143aad984,0xec2e81c3b0a987,0xec367503b0ca11],[0x104f00601f00901a,28762,0xec3a60803ec940,20744583],[0x903704a00701f],[0x1a03700901f007,0xeb3e2103b03841,0xec1a2303b0f885,0xec422383b0888d,0xec3623c3b1190e,61942033],[0x100b009007006005,14],[0x16009007006005],[0x100701c00900b005,0x100e03702b071034,0x4800600c,61864462]])) (
  TL [[0x100606404a015009,0x1f01a04f,0xeaf260403ed141,0xeb0a8043abf9c1,0xeae261013b78c2,0xfb25183ab9a04,0xeb1e6303abb98a,0xfb203c3aca88e,0xeb362443acc850,0xeb3e6503ace852],[0x100f01600b049009,0x4f04a014026012,0xeb428203ac3a01,61651478],[0x101300d00900c007,38,0xeb468103ac5a01,0xeb3a8543ad2a11,61684259],[0x101e03702004a009,81938,0xeb1a8040400981,0xeb3e84813b8111,0xeb544603ad4915,61683865],[0x101c00600f04f041,0x106706500905c00b,20,0xeb2e4483ad5a07],[0xa008015010006,0xfd041003eb203,0xeb3243c3ad6a0a,0x109c88c3ad7920],[0x100604105c00f015,413775,0xeb6282413b6206,0xeb5e3683acd90d],[0x101001300d006015,0xa02604100801a,0xeb3a43c3ad9a04,61712931]]))) (TN (TN (TN (
  TL [[0x101d01203000d006,0xf01300e001,4106321],[0x103703302701901e,0x39001003038030,4106246],[0x100101202702000f,50339850,0xfce12003f0947],[0x101801701200d007,0x100e03b01e02701a,16,4106252],[0x1018013001010015,0x100503d00b03c00c,0xf00d006007017,18906],[0x103e01d011012009,98324],[0x101201a00d00900f,0x100102701f010006,12311],[0x1012009011007005,16387]]) (
  TL [[0x103704a01f005007,36890,0x4eb421003ea801,0x4f142303af2a07,20729997],[0x100900700e00b005,0x600c02601c,0xeb224183aa88c4,0xebe283813c120c,61606165],[0x101c00e009007005,45094,0xebe681c13c5a05,0xebae2383afa84c],[0x102800e009007005,0x1400302600b,0xeb262143aa9843,61848075],[0x105a006009007005,50,0xebe68003af8980,0xfb200c03ea802,0xebee8243aca885,4106319],[0x101c00e00f007005,0x1e022026009,20736321],[0x100600500102d009,0x101f00c01000e020,0x1500f01400d007,0x4efc81c3ab3a01,61852178],[0x100703504a005009,127002,0xff21043ae2980,0xebf22140415002,0xebf623403ed00b,61859982]])) (TN (
  TL [[0x100400900f012011,0x14013020,0xeadc7383ab49c3,0x4ed444403ec011,0xfb005404091d2,0xfea26013b5115],[0x1010021009007005,0x100200100b01d01c,16387,61458817],[0x102201601c00600f,0x2701e01a],[0x100700104902d04a,0x1036028063062019,0x1504100d,0xeae28483ab7a01],[0x100700105c041015,0xf00d036065,0x4ed280813b3a01,0xeae243413b4203],[0x102804a02d019007,0x4901102600d063,61577739],[0x1019041008007015,0x106502800104f04a,0x1102200f00d036,0xfac03c3ab9906,20668561],[0x101c00b00102d009,0x2001500f01400d,0xeaee8483abaa01]]) (
  TL [[50495506,0xfb2518043e846],[0x1021009010007005,0x100201700b01c00c,16387],[0x104c03601f007012,0x7d01301407e,0x4e2831c13b5085,0x4f2632c03fc947],[0x100b010009007005,0x100300201201c00c,4],[0x100b011007009005,0x1201f003010,0xfaa21803ea980,4180121]]))) (TN (TN (
  TL [[0x100101100501000b,0x101301f01900d01c,0x36027003,20617496],[0x102801201100701a,0x102601301901f009,39,20599054],[0x101102700600100f,0x1014013012054020,12,61468872],[0x102102d01f01000c,0x4701105601a055,0xea7a5143a9f940,0xea865283aa084a,61483086],[0x100600501002700f,0x101301a00d00c001,7,61483149],[0x100905701d00f011,0x101201000e027001,0x600c004014013,0x4eaa4443aa390c,63642],[0x100d02d01c001011,15,0xea7c80803fea01,0xfb28543a9ea03],[0x100c00502d04703f,0x101d01a00605501f,0x904900700e,0xea9273003fe8cc,61495822]]) (
  TL [[0x101e012048019007,303189,0xeb4e214043e983,0x4e284303b13a09,0x4f264443b0da0d,20750613],[0x100900600501200b,0x101d01102700d01c,0x3100701f00e,61925901],[0x1009006005001007,0x101e00c01000e028,0x1500400d019,61930002],[0x1077019009007005,0x2101000400300b,0x4f262483ad4885],[0x102800c009019007,67182663,0xec4a82c13bea08],[0x101f01a001010006,0xf00d01506d065,61872397],[0x101000701300601a,0x100801901601f001,0x1100f02101501c,0xfd031803ea803,0xec0a4343b14a09,61954523],[0x1a00600f015007,0xec0e43c03f4106,0xfaa4743b1591b]])) (
  TL [[0x13036012,0xeb4e12c3adca03,0x4ed42383ada94b,20686993],[0x101200b014011009,0x3602a01c,0x4ed460403ec141,0x4ed460803ec142,0x4ef071803f3943,0xfaa53013b80cc,0xfaa53c3ad48cf,20664468],[0x1f01a05404a009,0xfb200803ea801,0xfaa12c3abb884,61724814],[0x100f01c009007005,0x105400600a04100b,73776],[0x100f00a00901c006,0x101f01a005020015,0x5c054007,0xfaa3583add907],[0x102002700900a00f,0x300206b054],[0x101000900700f005,0x12030004],[0x102800e009007005,0x300d00b02d,0x4efa82013be200,61729291]])))) (TN (TN (TN (TN (
  TL [[0x101e02700900600f,172058,20511171],[0x103002a009007005,50],[0x1009006010007005,0x2c01a00b015],[0x15006009007005],[0x1009001007006005,16],[0x103301f009007005,0x1803200b02a034],[0x1009007001010005,0x601701500b008],[0x1012011001006009,0x101800500b014035,126983,0x4e4a80803ea9c2,20525571]]) (
  TL [[0x601a009007005,61806976],[0x106e01900e005007,0x2600900d04a,61811206],[0x9007005006],[0x100705a006005037,9,0xebce1043ae0940,0xebca71c3ac7844,61818955],[0x100900700e00b005,0x100600c03401f01c,72,0xebd683813c420a],[0x101c00e009007005,0x4800b01f034,0xebda81c13c4a03],[0x101e00900e007005,0x4800401200b01f,0xebde82c13b2208],[0x100600900701f005,90,0xebda8003af5980,61831690]])) (TN (
  TL [[0x101e00d03300801f,0x102705d013019007,0x5c04a012,0xeac24503aad907],[0x102701900800701a,0x1d05c01c,61532422],[0x102700900701c005,0x3201f00301000b,4321433],[0x106001f018014007,0x5f03201e,0x4ec431c040d842,0x4ec232c041f147],[0x102700600d022001,0x103301d009015041,127002,0xfb40243ab1a08,0xfb40343ab2909,0xfb40383ab310d,0xead266c3ab390e],[0x104a05002600f001,0xd019041011022,0xfb402c13b39c7,20660683],[0x1061010041001015,0xf00d009,0x4ed28143ab1a01,0xeada66c3ab590d],[0x101000500102d009,0x101400d01c00701d,0x4901500f,0xeaca8083ab3a01,61561362]]) (
  TL [[0x101c00600501000b,0x101301a02001900d,61447],[0x101f018009007005,0x100200b02a01c001,204804],[0x100700600501c00b,0x1019034033027020,0x4c00f01301a,20787462],[0x102702001301f007,0x4c05c01c03a,0xfa850803ea141,20686981],[0x100702201000500f,0x102601c02e04f00b,30,20605442],[0x100100900700f005,0x32030003002022],[0x102702601301a007,0x101000e04c07b01c,75,0xfa450c0401141,4118540],[0x1001009017007005,67174442]]))) (TN (TN (
  TL [[0x102702204f02600f,0x1e00601c051,0xfb402003e8847,0xfc202813a2088,0xfa204c03e8811],[0x105202001100f001,0x1a00600d015,0xfb202003ec807,0x4e9e24403ec80f],[0x105001200b011005,0x101000902e007029,29,0xfda03003f380b,0xfce13c13a808e],[0x1050012011029009,0x100c01000e03802e,90114,0xfa203003e880b,0xfa203c139a08e],[0x100b00101901e01a,0x102e01000c006005,0x900f04f013,0x4ea24443a9d90f],[0x101201e01100901a,0x13020029,20615438],[0x100101000601a012,0x101f00c02000500b,0x900701e02200f,20553999],[0x101f01201101e007,0x101600e027009028,167990]]) (
  TL [[0x1021009010007005,0x1607300b01d],[0x100701c00900b005,0x100e02b029026012,0x1600600c,0xec028383ad0906],[0x1021010009007005,0x1600b01d,0x4e6260413c0980],[0x102d005001006009,0x100700c01000e01f,0x1501400d01a020,0x4f0a81c1389a01,45586],[0x100c00700501c00b,0x101d01202705d00d,0x904901f00e,0x10fa76c3b09a0d],[0x100b02d019047007,0x100600504a06e037,0x904904801000e,0xec2a8343aee980],[0x101900c01d01a007,0x101c00104706e01f,0x400f04803704a,0x10ea50c0418843,0xeb4a1143aaf984,0xfa204c3b0ba06,61946324],[0x101e01d01f00c009,0x101204a048037020,81982,61917707]])) (
  TL [[0x103701105c00f00a,0x101203002000901e,0x14043013,0xeada6083ab7181,0x102460c03f40c3,0xfaa2443acf90d,0x109c25c03ea895,0xeb6e46003ea898,61712537],[0x102603603000d006,0xf01300e009001],[0x1036030001006041,0x101f00c01000e00d,0x6500a02001c019,0x2635c13b3a05,0x1e060000a1d7],[0x106801301e009027,0x4301000e030050,0x4ee422803f0947,0xfc252c03ec04b],[0x101c068013027009,0x104303003302a050,40,0x109251c0424942,0x4ed424413ba08a],[0x1013001007006041,0x100801a03300e014,0x6600a02001e01c,0x1a75800180d6,0x8666c0007818],[0x101e02601c02200f,39,0xeb565183ad0846],[0x101201301e02600d,0x1005069027042043,0x3601000e006,0xeb665183ad1846,0xfb603003ec008,61721108]]))) (TN (TN (TN (
  TL [[0x1009011001012007,0x600500b004033,0xea6880803ea1c2],[0x101d011012009007,16387],[0x100f01101b00101d,0x100d01c03f01000e,0x1f00600c01901e,0xea6e4603a9a909],[0x100c01c00500101d,0x100900701b03f01e,0x1001100f027002,0xea6a80803ec9c1],[0x1e01f00601a00f,61456835],[0x100d01b00f001040,0x101e01d00e009015,0x1f00601a01c019,0xea744341389909,0x4e75c138990e,69912],[0x100d00f007001028,0x1022036019041011,48],[0x102700901c00f00b,68]]) (
  TL [[0x100101a01f006016,0x100c02100e02d005,0xd00b01c009007,0x4e2880403ea9c1,0x4f0281c03ea9c7,0x4e74003ea98f,0x2274400078d1,0x3a34c00081d2,104660],[0x100a005016006009,0x100b02d02101f01a,0xc010027026049,0xe75c03ec980],[0x9007005006],[0x101a006009007005,22,61864321],[0x1016009006007005,26,0xeb2e2143b00981],[0x101601f01a006015,0x9007005,0xeb9670403ea941,0x4ede31403ea944,0xfaa51803ec945,0xfaa5243ae49c6,0xebce63003ea94a,0xfaa13803ea94d,0xec0633c03fc94e,0xec0e5503b028d0],[0x501f01a006,0xec0620803ea800,0xfaa12803ec805,0x4f1c34403ed14a],[0x101601a01f007006,0x903704a,0xec1260403ea940,0xeb321143b02882,0x4f1462413c5186,0xec1a7503b058d1]])) (
  TL [[0x100b00a01c001015,0x101300d030041009,61460,61585677],[0x102a00b01400900f,0x30041022012],[0x102000904900102d,0x101504101c04a063,0x1401300d030,0xfb470c03ed1c1,0xeaf28383ab7a05,4196763],[0x104a063020006009,0x101f00c01000e005,7,0xeaf68280400980,0xeafe8383abe90c,0xeb0245403ed015],[0x106304a02d020009,0x100200c01c001049,0x22003013,0x10025040400940,0xeaea6140404942,0xfb451c03ed146,0xeb0871c3ac1987,0xeb0e2283ac2a07,0xfb403003ed14b,0xeb12238040080d,0xeb161483ac4091,61630868],[0x100502004a063009,0x2603701000e006,0xffa61c3abda01,61635090],[0x102604a00b049009,131111,0xeafa8083ac0a01,0xeb268443ac8a07,61647382],[0x101a005006041009,28703,0xeb2e4543ac1a01]])) (TN (TN (
  TL [[0x101d02d01f03f00c,0x400f04705501a,0xffa02803fe945,0xffa14403fe80e],[0x2d00503f,0xea7e8103aa0202,0xea9a47403eca16],[0x26031005,0xffa8083aa7a01,0xea828103aa1203,0xeaa684c3aa8a08,0xfb28680413219],[0x1202d00c005009,0xea888083aa4a01,0x104c44c3aa1a03,4280853],[0x100500601f01501a,0x5a009007016,0xfb25183aa59c1,0xfb213803ec94a,4280654],[0x101200f016011005,106525,0xeaaa80803fea01,61483524],[0x100102701f01a00f,0x12003002010,61515847],[0x100c010005001011,0x100200702105700f,0x1d03301202701e,0x4eac80403f81c1,61487618]]) (
  TL [[0x100700600501f01c,0x101a01000e02b009,0x2701304f,0x109231813cd903,0x4e2c4383aff908],[0x100700500600f01c,0x101000e02b04f00b,0x1203001f01a054,0xec024203ad5906,0x12760000f0d7],[0x101300800601f01c,0x101a01000502b00b,36943,0xeb5a3183b14902,0xec5a3543b04907,61962715],[0x101300f01a00601f,0x101e05c00a010009,0x8007021016,0xfd020c3b16982,0xec1641c3ad7886,61966875],[0x100701501e00801f,0x1a05c019,0xec5620c3b17982,0xec1a41c0427085,61966615],[0x101500a00b00f006,0x103001000502b04f,0x1a05402701e026,0xec1e41c3ad8906,0xe75c000f8d7,57368],[0x101505c00f00a01f,0x1a020009,0xec2241c03f4082,61966615],[0x100600b00d01c01a,0x100c01000e00501d,0x7008012027013,0xec6644c3b09907,0x1276800278da,4114907]])) (
  TL [[0x102d00900e007005,67162123,0x4efe80013bf180,0xeb7e82c13bea08],[0x1006015009007005,45146,0xeb7e8143adea04,4106319],[0x100900703f00e005,11,0xeb864543ae0a0e],[0x102d00700e005009,0x101301206d011020,0x1e030004,0xeb8a82013bf106,0x4f044400400810,0xeace4440400811],[0x100701b00b009005,106502,61749525],[0x1058006009007005,0x4a01b01f01a,0xeb9230803ea802,0xfaa01003ec803,0xeb8262003ec805,0xfaa02c3ae29ca,0xfb20303ae58cb,0xfb203803ea80d,0xeb9e3383ae688e,0xfaa13c3ae890e,0xfb204403ea810,0xfb204c3ae9852],[20543,0xea8083c0430900,0xea7e85803eca11,61778205],[0x102805902000900b,43,0x100272013c1900,0xeb9a83c13c220b,0xebaa35c0400995,4106264]]))))
noncomputable def s27_h8 (i : Nat) : List Nat := s27_hT8.get [] i
noncomputable def s27_chk8 (j : Nat) : Bool := stOKF false s27_T s27_t 7 131 s27_st7 (s27_st8 j) (s27_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C8_0 : sp s27_chk8 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C8_1 : sp s27_chk8 8 8 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C8_2 : sp s27_chk8 8 16 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C8_3 : sp s27_chk8 8 24 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C8_4 : sp s27_chk8 8 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C8_5 : sp s27_chk8 8 40 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C8_6 : sp s27_chk8 8 48 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C8_7 : sp s27_chk8 8 56 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C8_8 : sp s27_chk8 8 64 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C8_9 : sp s27_chk8 8 72 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C8_10 : sp s27_chk8 8 80 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C8_11 : sp s27_chk8 8 88 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C8_12 : sp s27_chk8 8 96 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C8_13 : sp s27_chk8 8 104 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C8_14 : sp s27_chk8 8 112 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C8_15 : sp s27_chk8 8 120 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C8_16 : sp s27_chk8 8 128 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C8_17 : sp s27_chk8 8 136 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C8_18 : sp s27_chk8 8 144 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C8_19 : sp s27_chk8 8 152 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C8_20 : sp s27_chk8 8 160 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C8_21 : sp s27_chk8 8 168 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C8_22 : sp s27_chk8 8 176 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C8_23 : sp s27_chk8 8 184 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C8_24 : sp s27_chk8 8 192 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C8_25 : sp s27_chk8 8 200 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C8_26 : sp s27_chk8 5 208 := span_ok (by decide +kernel)
theorem s27_C8 : sp s27_chk8 213 0 := (range_split s27_C8_0 (range_split s27_C8_1 (range_split s27_C8_2 (range_split s27_C8_3 (range_split s27_C8_4 (range_split s27_C8_5 (range_split s27_C8_6 (range_split s27_C8_7 (range_split s27_C8_8 (range_split s27_C8_9 (range_split s27_C8_10 (range_split s27_C8_11 (range_split s27_C8_12 (range_split s27_C8_13 (range_split s27_C8_14 (range_split s27_C8_15 (range_split s27_C8_16 (range_split s27_C8_17 (range_split s27_C8_18 (range_split s27_C8_19 (range_split s27_C8_20 (range_split s27_C8_21 (range_split s27_C8_22 (range_split s27_C8_23 (range_split s27_C8_24 (range_split s27_C8_25 s27_C8_26))))))))))))))))))))))))))
theorem s27_I8 : LevelNF false s27_T 8 213 s27_st8 := levelStepF s27_B s27_W s27_I7 s27_C8
noncomputable def s27_stT9 : BTree (Nat × Nat) := TN (TN (TN (TN (TN (
  TL [(0x4003002001099,335878),(0x27003002001005,0x52006004),(0x400307d002001,335878),(0x40030020010c8,335878),(0x4003002001005,0xc9052006),(0x300c002001005,0x52006004),(0xa003002001005,0x52006004),(0x4003002001005,0x78052006)]) (
  TL [(0x4003002001097,335878),(0x400300207b001,335878),(0x6098003002001,82)])) (
  TL [(0x300205f001055,24580),(0xd003002001055,0x52006004),(0x4003002001055,454662),(0x4003002050001,0x78052006),(0x4007003002001,0x78052006),(0x40030020b2001,335878),(0x3002050001099,0x52006004),(0x3058002050001,0x52006004)])) (TN (
  TL [(0x400305e002001,335878),(0x400305e002001,6),(0xa003002030001,0x52006004),(0xa00300203d001,0x52006004),(0xa00300205f001,0x52006004),(0x400300c002001,0xa9052006),(0xd00300c002001,0x52006004),(0xbb00300c002001,0x52006004)]) (
  TL [(0x700300205f001,0x52006004),(0x7040003002001,0x52006004),(0x701c003002001,0x52006004),(0x7074003002001,0x52006004),(0x4074003002001,335878),(0xd007003002001,0x52006004),(0xbb007003002001,0x52006004),(0x4007003002001,0x520060bc)]))) (TN (TN (
  TL [(0x3063002001005,0x52006004),(0x4003002001005,0xa9052006),(0xd003002001005,0x52006004),(0xbb003002001005,0x52006004),(0x4003002001005,0x6f052006),(0x300c002001035,0x52006004),(0x300c002001055,0x52006004),(0x300c002050001,0x52006004)]) (
  TL [(0x7003002050001,0x52006004),(0x4007002050001,335878),(0x6004007050001,82),(0x3002030050001,0x52006004),(0x300203d050001,0x52006004),(0x4003002050001,0x52021006),(0x300205f050001,0x52006004),(0x4003002050001,0xb8052006)])) (TN (
  TL [(0x30020500010af,0x52006004),(0x70030020010af,0x52006004),(0x4003002050001,0x52017006),(0x4007003002001,0x52017006),(0x40030020b0001,335878),(0x400d003002001,335895),(0x6014003002001,82),(0x3075002001055,0x52006004)]) (
  TL [(0x306300203d001,0x52006004),(0x40030020010cd,335878),(0x40030020ce001,335878),(0x306a00205f001,0x52006004),(0x400306a002001,335878),(0xbd00300205f001,0x52006004),(0x40cf003002001,335878),(0xd00300205f001,0x52006004)])))) (TN (TN (TN (
  TL [(0x3002050001005,0x52006004),(0x7003002001005,0x52006004),(0x3002030001005,0x52006004),(0x300203d001005,0x52006004),(0x300205f001005,0x52006004),(0x4003002001005,0xb8052006),(0x30a7002001005,0x52006004),(0x30ca002001005,0x52006004)]) (
  TL [(0x4003058002001,335878),(0x30020500b9001,0x52006004),(0x79003002050001,335878),(0x30020500ba001,0x52006004),(0x4003002050001,0x5208e006),(0x300205007a001,0x52006004),(0x400300207a001,335878),(0x4003002050001,0x82052006)])) (TN (
  TL [(0x400300c002001,0x6f052006),(0x4003031002001,335878),(0x4003002001035,0x78052006),(0x3002050001035,0x52006004),(0x7003002001035,0x52006004),(0x300205f001035,0x52006004),(0x4003002001035,0xb8052006),(0x40030cc002001,335878)]) (
  TL [(0x4007003002001,0x6f052006),(0x4003016002001,335878),(0x40b4003002001,335878),(0x300205f030001,0x52006004),(0x3063002030001,0x52006004),(0x4003094002001,335878),(0x40b6003002001,335878),(0x300205f03d001,0x52006004)]))) (TN (TN (
  TL [(0x300c002030001,0x52006004),(0x300c00205f001,0x52006004),(0xa00300205d001,0x52006004),(0x400300205d001,335878),(0x40cb003002001,335878),(0x300c02a002001,0x52006004),(0x300c05e002001,0x52006004),(0x300c05e002001,24580)]) (
  TL [(0xd003002050001,0x52006004),(0xbb003002050001,0x52006004),(0x4003002050001,0x520060bc),(0x4003002050001,0x6f052006),(0x7003002001073,0x52006004),(0x4003002001073,335878),(0x7003002030001,0x52006004),(0x700300203d001,0x52006004)])) (TN (
  TL [(0x4003075002001,335878),(0x4003002001055,335991),(0x77004003002001,82),(0x4003002001055,491526),(0x3002050001055,0x52006004),(0x7003002001055,0x52006004),(0x3002030001055,0x52006004),(0x300203d001055,0x52006004)]) (
  TL [(0x40030020010ab,335878),(0x4003002083001,335878),(0xb004003002001,335878),(0x24004003002001,335878),(0x6004003002001,149),(0x400d003002001,454738),(0x96004003002001,335878),(0xd0004003002001,335878)]))))
noncomputable def s27_st9 (i : Nat) : List Nat := getW swAt (s27_stT9.get (0,0) i)
noncomputable def s27_hT9 : BTree (List Nat) := TN (TN (TN (TN (TN (
  TL [[0x100e009007005001,0x400300200f00d,0x4e221483a9894b],[0x100d00f009005001,0x1017016010015007,24,0xea6871813891c5,0xfa805003ea853,0xfa805c03ea856,4110361],[0x101f01a001016006,0x22018002017,0x4e2c5103a9a942,0xea7431c3a9b945,0x4e30540138b8cb,0x4e34544138c851,20498772],[0x100f009007005001,0xd003002021026,0x4e3852c3a9da02,20506704],[0x100f012005009001,0x27007014,61448642],[0x100700f005001006,0x102801a01e00d016,0x1801701102a029,0xea7a3383a9b1c3,0xea824543a9f8d2,18776],[0x102a00f00d00b001,0x102801501001e011,0x3002701600502f,0x3035c000b8d6,0x4e4046000039d7],[0x101400f012001009,0x2701e004,61456834]]) (
  TL [[0x100d036004003001,33689622,0xed6e52c3b4a84b],[0x107d07e004003005,0x1702102a001,0xeabe20413da140,0xeac4108139f941,0xec262143ac8942,0xedb251c13cb0c7,0xed7252c3b4b8cb,62302354],[0x23017004003,0xeb265003ab1840,0xeb285043ab2041,0xed7e5143b4c845]])) (
  TL [[0x2a02601402200f,0xec1a8183aeaa01,0xeade5201397147,0xebf253c3af984f,0x4eea14c1397051],[0x104201301402600d,0x101d01a04301201e,0x2702a01700100c,0xebea1343b07a03,0x4eec6383aff94d,0x1e36013bb992,61901339],[0x1028004012014011,254006,0xeba45083ae8941,0xec0252c3afb84b,0xec282443b0988e,61900946],[0x101c00404a020009,0x101406a01200b02a,0x4804700e,0xebbe2143ace843,0xec2a83413bc90c],[0x105c01c02000900a,0x106b00600104a054,0x1f01a012030,0xfb200c03ea802,0xec2a41c3af0885,0xec302443b0b88c,0xec3225403ea852,61921557],[0x101402a00f004005,0x1702100700106c,0x4ef231c3af1885,0xec2e52c3b0e947,20699215],[0x103100e009007005,0xd00b02d,0xec428183b0fa05,0x4efe81c13bf187,0xec4684813bea0f],[0x100e00900700b005,0x101602801e03003f,0x4a048031047021,0x4efe40013bf080,0xfaa0143ad1844,0xec4a6280400806,0x4f0233013c020a,0xfaa5383b139cc,0xec547383b1498e,0xec5a14c3b15a0e,0x100205403ea814,0xec623543b17895,0xec6a1643b19915,4417626]])) (TN (
  TL [[0x102a02601602200f,0x1017021004001027,50429954,0x4e321241399047,0xeafe64413a1850,20588948],[0x2a026022016,0x4e8c1083aa0840,0x4e841103ab4843,0xeaee11c3ab9846,0xeb0252413a3848,0x4e9013013a294b,0x4e9253413a404d,20598862],[0x100501003000b01d,0x102802101c001017,0x2601f02f,0xfb2544139c90e,20566296],[0x100501003000b01e,0x102a01c001033018,0x1f05202f01d021,0x4e96360139d10e,20566296],[0x102704401000f00b,0x102200502104f02f,0x1e01d02a01c001,0xeade21813a69c0,0x4e6a324139a808,0x5072c13a7189,0xfb214c000b18e,0xfb205803ea014,0x4c75800258d6,0x9835c03ea017,0x4e6a26000039d7,0x100406400021d8],[0x1050012011009029,0x102000101003802e,0x1e00601a01d,0x4e662303ac2106,0xfce0343ac290c,0x4e8024003f680e,0x4e7c2443abf910,0xfce1483ac3911],[0x101701600601e01a,0x102601801302a01c,0x3602905003a,0x4e9444413a88cd,0x10081543ac4992,61626904],[0x101601f00601a00f,0x101701c001030012,0x2200200c,0xeb1a648139a0cd]]) (
  TL [[0x101604f01a005006,0x101000900f00701f,0x4c04b008,0xfb2500138e080,0xfc21083b51980,0x4ed23203afc886,0xecd243413b48cd],[0x1f01a010006,0xfb20183b4d883,0x4e383603b36907],[0x102101a00601f016,0x800a05c010,0xed3a20c3b52982,0xecde41c3afd846,0xed5276c3b538d8],[0x101f01a021006016,0xf01005c04f00a,0xfb250813b8882,0xebfa2183b55982,0x4e383583b38907,0xed5a66c3b538d7],[0x102102202601600f,0x102702a00100400a,0x3018002017,0x4e321243b31846,0x4e8a65013ce04d],[0x101601f00601d01a,0x100c01702105c010,0xa026018013002,0xed5e60c13cd082,0xebfe1183ae0985,0xed628603b39907,62233051],[0x100f00601f01d01a,0x101601700a04f010,0x802200200c,0xecea41c3b5a983],[0x104f05c00f03301f,0x801401801000a,62109959]]))) (TN (TN (
  TL [[0x101200e02700900f,0x1016014026021001,28685,0xfaa5383aab202,4106326],[0x101001201100f009,0x1038014021001004,24],[0x102401200d017007,0x101d01a01300c018,0x2a01e026003001,0xfae50813888c2,0xeaae80c1395183,0x4e5862c1395985,0xeab2648000b18e,0x127600013855,61528600],[0x100c01200d00900f,0x101400200101d01a,0x1700702701f,61532675],[0x1003009011012007,67170305,0xeabe444138e9c2,0xeac64603ab0895],[0x101f00f00601a001,0x1e00200c029011,0xead03483ab31c3,61557013],[0x101e00d00f02a001,0x1027030028006011,0x14043042041029,0xeada8143ab61c3,0x4e5c244040084e,0x44454138f0d2,61571224],[0x100701a016005006,0x100b00100902b01f,0x2902801e04501c,0x10020183a9e881,0x4e60330139798a,0x1c3483ab88d1,0x9035000238d3,0xeae645413990d5]]) (
  TL [[0x100e01a016005006,0x102101000900701f,0x3301d00a008070,0xfaa5003a98880,0xea8a2043b1c980,0xecc220c3aa3082,0x4f0e62803ed046,0x4ed234413b48cc,0x8e35813b38d5,0xecc636000240d7],[0x100701a016005006,36895,0xea8e2043b14940,0xec8a6203af7845,0xecce3343b328cc,62081230],[368662,0xec565003b11840,0xeb521083b35841,0xeb6650c3ad8843,0xec2a5103af8844,0xec8e6183b20846,0xeca251c3b27847,0xecbe5203b2c848,0xecde1283b36849,0xece61303b3884b,0xecee1383b3a84d,62114126],[0x100600c009007005,0x101d021017030002,49,0xfaa00c3b3d981,0xecca8483b3ea0e],[0x100b019007009005,0x103401801f01e003,0x37033031021072,0xed028383b3f981,0x645583b33a12,147609],[0x101a019006005007,0x101601407402804a,290830,20746373],[0x100b020009007005,0x1031021026022004,50,0xed0660413c0980,0xeb561103ab8982,0xed0a8383af9886,0xecd284813b49d2],[0x101f01a005006009,0x1016014075020007,0x4804700e,0xed0e2183b1d980]])) (TN (
  TL [[0x103703301901f007,0x102101604a048001,0x2d01e009031047,0x4eb680413ad1c1,0x4eb463c03ea947,0x26340002da0f,0x1e34400019d0,0xeb6284800089d1],[0x101003300101501f,0x100801e00a01a016,0xf01805c,61704461],[0x101c00304a019007,0x101405d00b05502a,290830,0xeb6683413af90b,0xeb6c4503ada910,0xeb7245c3adb896],[0x101901c01f007008,0x103000600103305c,0x3701a05d,0xeb6641c03ea802,0xeb782403add88b,0xeb7e4503ade894,0xeb8645c3ae0896],[0x106002a014003005,0x1702100105f,0x4ebe31c13b2842,0xeb6a32c3ae2947,0xeb8e2483add94b],[0x103001801e003014,0x5d025053,0x4ecc1041396040,0xeb825183adb846,0xeb902343ae3889],[0x2a023017014003,0x4ebc104138d840,0xeb865143adc845],[0x100602202600f001,0x100d027014043050,17,0xeb968143ae49c3,0xeb9c73803ed00e,0xfb404803ec010,0x4e7a7483ae80d2,0x108e15c03ec014,61770139]]) (
  TL [[0x1019013033014009,0x100e02700f037079,0x2607802101801e,0xfaa5043b63180,0x4ed421813b9882,0xed90820138c9c8,0xfaa53400021cc,0x3e34c000b18d],[0x101600f00d003001,0x4002021011036,20746315],[0x107a021014003005,0x1703102a001055,0x4f5620413d5140,0x4f5a10813d6141],[0x102200b02600500f,0x9016007027,0xed9272413a69c3,0x4e9c74803ec94e],[0x101e02a02601c00f,0x1004029030022027,0x18002017021016,0xed0611c3b06905,0xed9832c3b51947,0xebaa43800019cd],[0x104f02602200f005,0x105c01001d009007,311318,0xfce5043b64980,0x4e9c60c139a982,0xfa805c03ea014],[0x102201f01a006016,0x101700400105c00a,98306,0x4f5c50413b2841,62140614],[0x101a014013026007,0x104c00c00f02704b,0x1600201701d01e,0x4f5e60c0401142,0x4eee6483b66a09]])))) (TN (TN (TN (
  TL [[0x100b02d009007005,0x100d02a031021001,204836,0xea7280c1390a01,0xea7a6203aa1a07,0xea8e8483aa29d2,4106326],[0x100701a015005006,0x100801001600901f,0x1800d01700100a,0x4e383183a988c2,0xea8e4343aa28cd,0x1e36003ea855],[0x100d002009007005,0x1700b02a01d001,61491662],[0x100b003007009005,0x102a03403300101f,0x1803200d02701e,0xea9a7383aa5a07],[0x100400900f007005,0x1200d026001,0x4e46738138e9c3,4114518],[0x101200f006005009,0x101f001014007011,24,0xea9e25413921c2],[0x100c01f01201700d,0x101000e001030036,0x2a01a020026002,0xeaa48081393982,0x2c63403ea943,0xfb204403ea80e,0x1275400039d4,4106328],[0x101e02701f018007,0x100103801303a00e,0xd01602a003021,0xeaa88081394182,0x4e3a31803ea143,18901]]) (
  TL [[0x103f03002801e02a,0x22003018017,0xea883083aa18c0,0xec6e11c1390886,0x4f021283b1c947,0x4e2e32c3b1d94a,0x4f021443b1e90e,61989201],[0x100c00e009007005,0x3100b030,0xec828483b1f980],[0x100900700e031005,303142,0xec4a50013be880,0x4e5e50413c0180,0x4eb411013c3142,0x4ec83243af5845,0x4efa7283b219c9,0xec8a62c13c394b,0xec8e82c3b231cb],[0x101e00e009007005,0x4803403100b01f,0xec968003b24980,0x4ec883c3b26a0c,62028306],[0x104a01900e005007,0x100901405502806e,71,0xec8682413ad085,62032397],[0x100b00e009007005,155697,0xecaa8003b29980,0xeb4a11013c0981,0xecae82c3af6886,0xecb284813c6211],[0x100e02200700f005,0x101702a001009026,50429954,0x4e605043b2da00,0x4ed252c139a942],[0x104a02000e005009,0x104701401206f007,72,0xeb4e10c3b13980,0x4efa8243b2e886,0xecbe83413c610b]])) (TN (
  TL [[0x101201e011028007,0x102700303600901f,0x1301900601c001,0x4e8a440139f88c,0xeb242543ac7911,0x342600014997,61643032],[0x1053017001016006,0x2302201800201f,0xeb2a5143ab2942,0x4ea832c3acc0c7,0xeb365443acd051],[0x101101e01200f001,0x2004014027,0xeb2c7083aca9c1,0xfb25343ace84d],[0x101f01a01d04700c,0x100100505503102d,0x900702100e016,0xeb428043acf9c1,0xeb2e80c3acc202,0x5461c3ad1947,0xeb4a1443ace94c,0xeb4e54400078d1,0xeb5284800089d1,0xeb581603ad5855],[0x101d01f00601501a,0x100a008016001010,61463,0xeb5243403ec94c],[0x100101f02701a00f,0x1200201d007016,0xeb3270c3ad6a01,61691986],[0x100101a00601100f,0x101401600901f012,33603588,0xeb602543ace1c2],[0x1025018001016006,0x102200201701a028,80,0x4eb014413ab8cb]]) (
  TL [[0x101900a01f007008,0x1009037028011033,0x1a025012036006,0xec022143b4f842,0xecf241c3b5b886,0xed742443b5c88c,0xed5a2503b54893,0xed7625413a2914,0xed662583b5e915,62257432],[0x100201e01702a006,0x22003018016028,0x4f3c1283b3d847,0xed8414413cf8cb,20775249],[0x101f017006010016,0x22018001002053,0xec0a1143aa5041,0xecfc31813d0945,20658254],[0x100601a009007005,0x1004017026030002,29,0xfce00c13cf180,20662729],[0x107800f01d026009,0x103000600e04a033,0x7004014021017,0xfaa5043b61180,0x4f4682003ea803],[0x105003002501802a,0x2201705300301c,0xec123143aa58c0,0xed4251c3b3f847,0xed8832c13d284a,62271569],[0x100801a018006016,0x100201700300105c,34,0x4f4e5043aa7041,0xed043183b05845,20658254],[0x101f00b009007005,0x100402601402701e,0x4c032003034033,0x4e5c21813d2980,20662729]]))) (TN (TN (
  TL [[0x103001a01f005006,0x9026001,0xeaee4543abb0d2,4106328],[0x100701600f005006,0x101e01c00100b01a,0x1f02204c04b028,0x4e603241397086,0x4e6672403f3949,0x4e683483ab88ce,18776],[0x101d01e02101000b,0x102f02a00101c028,7,0xfb2530139a8cc,0xeaf235803ec951,0x4e4a360139b0d7,20560152],[0x102a021009007005,0x101801703100104d,0x4a004022003,0xeace10c3aa0042,0x4e26114139c044,0x4e74334139c8cc,0x4e761403aba84f,0x4e781481392851,20523091],[0x102101e01a006016,0x101802301702a010,0x28022025,61593873],[0x102a01f01e01a006,1,0x4e7a3543abd0d2,0xfb21603abe915,4155736],[0x101c01a01600600f,0x102a00102802701e,41,0xfda53813980ce,0x4e68348139f1ce,0x4e7e350139e8d3,0x4e806601398098],[0x102a01e01a006016,40,0x4e80530139804c,0xeafa34013a08cf,20582609]]) (
  TL [[0x104701d01a00c007,0x104a01f048031019,0x1601302601701e,0xec6a5001388880,0xeb6e6143b44983,0xed166243afa846,0xece68343b46a09,0x426480007092,0xed1e86000049d8,62163419],[0x104701d01a00c009,0x104a03102000f01f,0x4014017049030,0xed2660c0436940,0x4f2a82413c8989,0x2c6383b3aa0d,0x426480007092,14807],[0x104a00901901f007,0x101e04803700f033,0x13014018026049,0x873000019cb,0x2c63c3b3ba0d,0x8e2580010993,100758],[0x1028003009019007,0x100403e012076055,290830,0xed2a2183afb885,0xecf283413cb10c,0xed304543b4b911,0xed324603b48896],[0x102101a016006015,0x100d00a00801001f,15,0x4ee231803ea945,0xfaa52c03ec946,0xecd643403ea94c,0xed3a35c3b4d8d6,62191963],[0x101101600f00d001,0x4003002021,0x4f2e1303b3084b,0x4f3013c138b04d,0x4f3414813cc850],[0x101f01d01a005006,38,0xfb201813cb883,62073101],[0x103301a01f005006,0x1300a010009016,0x4e2c20c3b50980,0xecce4340424846,20498648]])) (TN (
  TL [[0x1022029001016006,0x100201701f05001a,24,0xeba832c3ab5942,61778190],[0x102202600f014001,69645,0xeb987083ae59c1,0xebb252c3aeb84b],[0x26014003001,0xeadc5043ab6940,0xebba5143aed845,0x4edc12413b6846],[0x103002a014004001,13,0xebc252c3aef84b,0xebc82443af188e],[0x102d06302004a009,0x1047021016049001,0x2604202a048031,0xebca60403ed141,0xebd28043af39c1,0xfb450c03ed142,0xebb68143aeb985,0x10025200400947,0xebbe6300404949,0x863403af598f,0xebda244000a1d0,0x4444400078d1,0xfb454800021d1,0xebe07483af7992,0xebe62543af8a12,0xebea1643afa098,61847963],[0x100604100a04f015,0x101006500101605c,0x4202a01f01a021,0xeb9c604138e0c1,0xeb9a60813b88c2,0x4e7a60c13b88c3,0xebba8143aec985,0xfb41343af098c,0xebe03343af788d,0xfb203c3af890d,0xebf22440424850,0x108e15003ec853,0xfb20583afd095,0xebf615c00069d6,0x2875c00218d7,0x1e3603afe898,0x87600011118,0xec0266c3aff859],[0x103603000d026009,0x100c01d042006001,0x1402a00701f002,0x4eda8143b01a01,0x1e3443b031ce,0xfb254800021d1,36890],[0x1027043013014009,0x101603000106801e,0xd04202a01f033,0xec0e80413b5181,0x4ee630c03ec142,0xec1281c0424943,0x1e3443b061ce,0x4e5c2540424952,20664472]]) (
  TL [[0x100d014016004001,50339873,0xed0e12c3ac19c7,0x4f6013c13d804c],[0x107c021014004005,0x1703102a001,0x4e665041399940,0xeaa01083ac2981,0x4f643303ad7843,20813903],[0x101c02301801702a,0x22003069025,0xed5e5183b44846,0x4f5e1283b67888,0x4f5e1383b6808c,62294484],[0x1025018017006016,0x100307400100207b,34,0xeb145043aad041,0xeda823013bb045,20688974],[0x23017014004,0xeb165003aad840,0xeb185043aae041,0xed625143b47845],[0x1025014003036012,0x5303e013,0xec222103b68982,0xed665183b48846,0xedac2383b6a88a],[0x101e01701c01200f,0x1021016002004027,12312,0xed6a5183b49846,0x4ebc230138d888],[0x1017053006016012,0x102200100200401f,98339,0xedb02303ac7141]]))))
noncomputable def s27_h9 (i : Nat) : List Nat := s27_hT9.get [] i
noncomputable def s27_chk9 (j : Nat) : Bool := stOKF false s27_T s27_t 8 213 s27_st8 (s27_st9 j) (s27_h9 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C9_0 : sp s27_chk9 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C9_1 : sp s27_chk9 8 8 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C9_2 : sp s27_chk9 8 16 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C9_3 : sp s27_chk9 8 24 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C9_4 : sp s27_chk9 8 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C9_5 : sp s27_chk9 8 40 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C9_6 : sp s27_chk9 8 48 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C9_7 : sp s27_chk9 8 56 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C9_8 : sp s27_chk9 8 64 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C9_9 : sp s27_chk9 8 72 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C9_10 : sp s27_chk9 8 80 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C9_11 : sp s27_chk9 8 88 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C9_12 : sp s27_chk9 8 96 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C9_13 : sp s27_chk9 8 104 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C9_14 : sp s27_chk9 8 112 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C9_15 : sp s27_chk9 8 120 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C9_16 : sp s27_chk9 3 128 := span_ok (by decide +kernel)
theorem s27_C9 : sp s27_chk9 131 0 := (range_split s27_C9_0 (range_split s27_C9_1 (range_split s27_C9_2 (range_split s27_C9_3 (range_split s27_C9_4 (range_split s27_C9_5 (range_split s27_C9_6 (range_split s27_C9_7 (range_split s27_C9_8 (range_split s27_C9_9 (range_split s27_C9_10 (range_split s27_C9_11 (range_split s27_C9_12 (range_split s27_C9_13 (range_split s27_C9_14 (range_split s27_C9_15 s27_C9_16))))))))))))))))
theorem s27_I9 : LevelNF false s27_T 9 131 s27_st9 := levelStepF s27_B s27_W s27_I8 s27_C9
noncomputable def s27_stT10 : BTree (Nat × Nat) := TN (TN (
  TL [(0x4003002001005,335878),(0x400300c002001,335878),(0x4003002001035,335878),(0x40030020010af,335878),(0x6004003002001,335895),(0x4003002001055,335878),(0x6004003002001,491602),(0x4003002050001,335878)]) (
  TL [(0xbc004003002001,335878),(0x6004003002001,454738)])) (
  TL [(0x4007003002001,335878),(0x4003002030001,335878),(0x400300203d001,335878),(0x6004003002001,335905),(0x400300205f001,335878),(0x6004003002001,753746),(0x400d003002001,335878),(0x40bb003002001,335878)])
noncomputable def s27_st10 (i : Nat) : List Nat := getW swAt (s27_stT10.get (0,0) i)
noncomputable def s27_hT10 : BTree (List Nat) := TN (TN (
  TL [[0x1003025023024001,4,0xea665083a988c2,0x4e365103a9b1c2,0xea725143a9b8c5,0xea7a51c3a9d946,0xea7e528138d949,0xea8652c3aa084b,0xea8e1343aa284c,0xea92138139114d,0xea9a13c3aa594e,0x4e525403aa7850,0xeaa65443aa8851,0xeaae14c3aaa852,0xeab2550138d854],[0x100202304502a016,67121189,0xea7c1083a9d840,0x4e5a1103aad843,0xeabe11c3aae845,0x4e5a1243ab0848,0xeacc12c3ab184a,0xead272c3ab40cb,0x4e5a1343ab584c,0xeade2383ab684e,0xeae64383ab88ce,0xeaf01403abb04f,0xeaf414413a6150,0xeafa1483abd951,0x4e5a1503abf853,61606228],[0x1003053002023001,4,0xeb087083ac19c1,0xeab851c3aad946,0xeb0e12c3ac294a,0xeb161383ac494b,0xeb181443ac694e,61632849],[0x1014003053025001,0x4002023018,0xeb207083ac79c1,0x4eb251c1396946,0xeb2652c3ac884b,0x4eba14413ae04e],[0x105d05302a014003,35,0x4ebc104138d840,0xeb2e5183aca846,0xeb342343acc889,0xeb3a4403acd88f],[0x1022004026014001,0x25002023,0xeb3e5043a9b8c1,0xea703083ad09c1,0xeb447083ad0142,0xeb4a8103ad1984,0xeabc51c3aae946,0xeb5212c3ad398a,0xeb5a1303ad594b,0xeb622383ad784d,0xeb601403ad704f,0xeb661483ad9091,61712788],[0x2306a02a014004,0xea801043a9f840,0xeb4e2103ac2842,0xeb725183adb846,0xeb7622813bd047,0xeb7823813bd04b],[0x1003025002023031,4,0xea622003ade840,0xeb826003adf940,0xeabe5043aa0841,0xeac05083aa1042,0xeb221103ac3843,0xeb521143aca944,0xeb861203adb945,0xeb8e1243ae2988,0xeb961283ae4949,0xeb9e5283ae68ca,0xeba662c3ae894b,0xebaa82c3aea1cb,0xebb21343aeb84c,0xebba1383aed94d,0xebb013c3aef94e,0xebb85403aed050,0xebc05443aef051,0xebc614c3af0852,0xebce5503af2854]]) (
  TL [[0x3023025053014,0x4e5a500138d840,0x4eb250413af041,0xebfe5183af2846],[0x2303e053004003,0xeb025003aac840,0xeb045043aad041,0xec622143ada884,0xec025183af3846,0xec682383b1988a,0xec6a4443b1588f]])) (
  TL [[0x1002023070021016,67121189,0xea881043aa1840,0xebd62083af4842,0xeb1210c3ab4982,0xeb2e5103ac9844,0xeb725143ad5845,0xeba62183ae8846,0xebaa4183aea0c6,0xebde1243af6848,0xebdc1303af884a,0xebe41383af804d,0xebea1403af984f,0xebf23443afb851,0xebfa14c3afd852,0xec025503aff854],[0x1003053023017002,4,0xea8a1043b01980,0xea9c1083ab0941,0xeb5a1143aba942,0xec0c71c13bd145,0xebda52c3aeb84b,0x4f445383b0384e,0x4f485443b04851],[0x1003014053025018,67117091,0xea8e1043b05980,0xeaa01081396941,0xeb5e1143abb942,0xebb212c3b071c7,0xec1e1383af794b,61900881],[0x1074053016014003,35,0x4f501041391040,0xec2621013d4941,0xec2c2343aed846],[0x1023004026014022,151554,0xec2e5003a9b880,0xea921043b0c980,0xeaa41083ab1941,0xeb1610c3abc942,0xeb6221413ae044,0xec3651c3ae68c7,0xebba12c3b0f1c7,0xec0e1303af894b,0xec1413c3b0784d,0xec3e1483b09050],[0x23075016014004,0xeaa81043aa5840,0xeb1a1083abe141,0xebbe1183b10885,0x4f6212c13d1047,61939854],[0x1018014017002023,67121189,0xeafa5003aaa840,0xeafc5043aab041,0xeb366103b12982,0xebc21183ad9845,0xec4e61c3afd946,0xec5062c3b0f84a,0xec528443b1004e,61954516],[0x1022053017002023,0x14003004,0xeafe5003aab840,0xeb005043aac041,0xebc61183b16982,0xec5e61c3afe946,61964683]])
noncomputable def s27_h10 (i : Nat) : List Nat := s27_hT10.get [] i
noncomputable def s27_chk10 (j : Nat) : Bool := stOKF false s27_T s27_t 9 131 s27_st9 (s27_st10 j) (s27_h10 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C10_0 : sp s27_chk10 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C10_1 : sp s27_chk10 8 8 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C10_2 : sp s27_chk10 2 16 := span_ok (by decide +kernel)
theorem s27_C10 : sp s27_chk10 18 0 := (range_split s27_C10_0 (range_split s27_C10_1 s27_C10_2))
theorem s27_I10 : LevelNF false s27_T 10 18 s27_st10 := levelStepF s27_B s27_W s27_I9 s27_C10
noncomputable def s27_stT11 : BTree (Nat × Nat) := 
  TL [(0x6004003002001,82)]
noncomputable def s27_st11 (i : Nat) : List Nat := getW swAt (s27_stT11.get (0,0) i)
noncomputable def s27_hT11 : BTree (List Nat) := 
  TL [[2,0xea665003a98840,0xea685043a99041,0xea6e10c3a9a842,0xea761103a9c943,0xea7e1143a9e944,0xea861183aa0945,0xea8e51c3aa2847,0xea965203aa4848,0xea8c1283aa2049,0xea9412c3aa414a,0xea9a1303aa614b,0xeaa21383aa784d,61512014]]
noncomputable def s27_h11 (i : Nat) : List Nat := s27_hT11.get [] i
noncomputable def s27_chk11 (j : Nat) : Bool := stOKF false s27_T s27_t 10 18 s27_st10 (s27_st11 j) (s27_h11 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C11 : sp s27_chk11 1 0 := span_ok (by decide +kernel)
theorem s27_I11 : LevelNF false s27_T 11 1 s27_st11 := levelStepF s27_B s27_W s27_I10 s27_C11
theorem s27_L : LowN false s27_R s27_T 12 := lowSearchF s27_B s27_I11 (by omega) (by decide +kernel)

def stopT : Nat := s0_T
theorem stopB : baseOK stopT [0, 1, 2, 3, 4, 5] s0_E = true := s0_B
theorem stopL : LowN true [0, 1, 2, 3, 4, 5] stopT 11 := s0_L
def target : (Fin 6 → Bool) → Bool := fun x => (18368189366657908864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graph : Sig := W stopT
theorem graph_proper : proper graph := (baseOK_ok stopB).prop
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [←theList,List.map_ofFn]; rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r graph = target (sample r) := by unfold target; decide +kernel
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sampled]; rfl
theorem physical (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u=false → ∀ g ∈ C.gates, isNot g=false)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x)=target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u graph k theInputs.toFinset := by
  have b := baseOK_ok stopB
  have goalEq : (execute C.gates theInputs).getD C.output zero = graph := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j,hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)
  have out := get_rep (u:=u) (execute C.gates theInputs) C.output
  rw [goalEq] at out; unfold Repr at out
  have pg : bit 0 graph = false := by change bit 0 (W stopT) = false; have := b.plain; unfold plainWord at this; simpa using this
  rw [nrm_id pg] at out
  obtain ⟨k,S,hk,run,sub⟩ := extract (u:=u) C.gates theInputs legal mono graph_proper (out.resolve_right (fun h => h graph_proper))
  have ns : theInputs.all plainWord = true := b.plainR
  rw [nrm_map ns] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r,s,hd,iso⟩ := b.ess a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5] stopT L) : ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit; omega
theorem mtopL : LowN false [0, 1, 2, 3, 4, 5] stopT 12 := s27_L
theorem tooSmall (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11) : False := by
  classical
  obtain ⟨C,legal,hs,correct⟩ := h
  have hs' : C.gates.length ≤ 11 := hs
  by_cases mono : ∀ g ∈ C.gates, isNot g = false
  · obtain ⟨k,hk,run⟩ := physical false C legal (fun _ => mono) correct
    have le := List.countP_le_length (p := fun g => !isNot g) (l := C.gates)
    exact excludes (u:=false) (L:=12) mtopL k (by omega) run
  · push Not at mono
    obtain ⟨g,hg,hop⟩ := mono
    have lt : C.gates.countP (fun q => !isNot q) < C.gates.length := by
      rcases Nat.lt_or_ge (C.gates.countP (fun q => !isNot q)) C.gates.length with h | h
      · exact h
      · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g hg; simp [hop] at eq
    obtain ⟨k,hk,run⟩ := physical true C legal (by simp) correct
    exact excludes (u:=true) (L:=11) stopL k (by omega) run

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 12 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by unfold target; decide +kernel⟩

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 12 ≤ t := by
  intro t h
  by_contra! small
  obtain ⟨C, legal, size, eval⟩ := h
  exact tooSmall ⟨C, legal, by omega, eval⟩

end PEqualNP.Outside.V_meta_79146__k12_aux

theorem PEqualNP.Outside.V_meta_79146__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368189366657908864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368189366657908864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_79146__k12_aux.upper, PEqualNP.Outside.V_meta_79146__k12_aux.lower⟩
