import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_97285__k11_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

-- Backward extraction: NatReach d roots p bank + Avail d bank T -> RunD d (T &&& d) s ws!
theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

-- Essential variable lemma + lower_slice + lower_base + lower_iso!
theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

-- moveBits & lower_iso!
def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

-- lower_slice!
def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

-- poolCut (compact 52-bit hint!) + covers + eval6 + bar!
def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

-- covers, eval6, hw256, hk, bsr, bar, bar_all!
def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

-- Fast bitmask-decorated covers (150x faster than per-pair testBit!)
def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

-- Bridge: HasCircuitSize 8 fG s -> Lower mask256 xs256 (enc256 fG) lb -> lb <= s!
def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    -- Use gvN_step directly on roots=roots:
    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0x5ff5fffffffffffffffffffffffffff05ff5fffffffffffffffffffffffffff
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x53f5f7f777f7f7f777f7f7f777f7f7f053f5f7f777f7f7f777f7f7f777f7f7f
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_125
def pairsG : List (Nat × Nat) := [(109, 45), (121, 57), (124, 60), (125, 61), (109, 77), (121, 89), (124, 92), (125, 93), (109, 101), (109, 105), (121, 105), (109, 108), (124, 108), (121, 113), (124, 116), (125, 117), (121, 120), (124, 120)]
def r1sG : List Nat := [109, 121, 124, 125, 109, 121, 124, 125, 109, 109, 121, 109, 124, 121, 124, 125, 121, 124]
def r2sG : List Nat := [45, 57, 60, 61, 77, 89, 92, 93, 101, 105, 105, 108, 108, 113, 116, 117, 120, 120]
def mpG : Nat := 0x3ffff
def pool6G : List Nat := [137977924496685]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 3 => 1
  | 4 => 17
  | 5 => 22
  | 6 => 11
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x1a7b7f3
  | 4, 0 => 0xe19ae1ba8e4131f76ce462b3541ca4a150d9aa3e4617ed913e204ff533cb8e3b303dfaa62e84b7a126b588ba2584e7c41ba6844c1a4b9ea119b91a69194497d10a56e82f
  | 5, 0 => 0xa59ba27ea1fd858b92dc1ed98e4131f7899b87004de2b41b4b47c66943d63abd43bd525e4247f68c4141f09638ae4df032f6eec431a453502a73237227c49da720e08efe1c9656d2195695a7100073090909dba0050396c3
  | 6, 0 => 0xc3e03a508b63455073bf584e5c54911351458ca534396c8b328aca9e31a45350135681860437be2d040579be
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc000000000000000000000000033000000000000003300000000000000c000c00000000000c000c000000000022222222222222222222222222222222cccccccccccccccc00000000000000030303030303030303030303030303030cc0000000000000000000000000000022002200000000000000000000000000
  | 0, 1 => 0x888888888888888800000000000000033330000000000003333000000000000c0c0c0c000000000c0c0c0c0000000033003300330033000000000000000000c0c0c0c0c0c0c0c000000000000000022002200220022000000000000000000cccc0000cccc0000cccc0000cccc00030003000300030000000000000000000
  | 0, 2 => 0xc000c000c000c000c000c000c000c0022002200220022002200220022002200cccccccc00000000000000000000000330033000000000033003300000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f3003300330033003300330033003300cccc00000000000000000000000000030303030000000000000000000000000
  | 0, 3 => 0xcccc0000cccc0000000000000000000222222220000000022222222000000000000000000000000cccccccccccccccd1111111111111111111111111111111cccccccc00000000cccccccc00000000000333300003333000033330000333300cc00ccccccccccccccccccccccccce2222222000000000000000000000000
  | 0, 4 => 0xcc00cc00cc00cc00cc00cc00cc00cc0000000333333333333333333333333880088000000000088008800000000033000000330000003300000033000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x20403
  | 4, 0, 0 => 0x2421074252418425759542421c042542cf42444c744844504182107438210742421cf438d10c42441cb42421ca42441c840841c141851034
  | 4, 0, 1 => 0x6490844
  | 5, 0, 0 => 0x6c90841d5408468356d209f3d5b24d10c525235e0d5b4847cb56e0084314950210355021037d4948454b52540960d4950278357495021149084307525209c555b08468c5
  | 5, 0, 1 => 0x482115454950210c58894821140242107425209655495028435
  | 6, 0, 0 => 0x6c948210366c90848c366c94844c366c94820cf66c94840cb66c948210c66c9482703600950210356c948d10366c90840cc66d28021036
  | 7, 0, 0 => 0x6c94821036
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffff4eeb6f75afbbffffedbddfd3b9afbb
  | 0, 1 => 0x6beeff4eeb6f77ffffb6f75afbbfd3badbdd
  | 0, 2 => 0xb6f75afbbfffffffff4908bfffffd3badbdd
  | 0, 3 => 0xfd3b9afbb000025044ffffc0b1100001afbb
  | 0, 4 => 0x6beeff4ee
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc7803000e06034a7bbfffc0d9ddc00000600
  | 0, 1 => 0x29ec3e00e364371ef03674006b0f83b818d0
  | 0, 2 => 0x637406bbffc031e0fc988b1efff8000d900
  | 0, 3 => 0xf8380a70b0003f5844ffc3c1f11387fca700
  | 0, 4 => 0x3840000ff0182f00ee
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 18 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 18 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 36 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 36 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 36 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 36 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 17 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 17 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 22 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 22 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 11 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_125 goal_125 := by
    have h0 : isConstB dom_125 goal_125 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_125

theorem low_125 : Lower dom_125 roots_125 goal_125 8 := S_125.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(7, 3), (7, 5), (7, 6), (15, 11), (27, 11), (15, 13), (15, 14), (23, 19), (27, 19), (23, 21), (23, 22), (27, 25), (27, 26), (31, 29), (31, 30), (39, 35), (39, 37), (39, 38), (47, 43), (59, 43), (47, 45), (109, 45), (47, 46), (55, 51), (59, 51), (55, 53), (55, 54), (118, 54), (59, 57), (121, 57), (59, 58), (124, 60), (63, 61), (125, 61), (63, 62), (126, 62), (71, 67), (71, 69), (71, 70), (79, 75), (91, 75), (79, 77), (109, 77), (79, 78), (87, 83), (91, 83), (87, 85), (87, 86), (118, 86), (91, 89), (121, 89), (91, 90), (124, 92), (95, 93), (125, 93), (95, 94), (126, 94), (103, 99), (103, 101), (109, 101), (103, 102), (118, 102), (109, 105), (121, 105), (111, 107), (123, 107), (109, 108), (124, 108), (111, 110), (126, 110), (121, 113), (118, 114), (119, 115), (123, 115), (118, 116), (124, 116), (119, 117), (125, 117), (121, 120), (124, 120), (123, 122), (126, 122)]
def r1sG : List Nat := [7, 7, 7, 15, 27, 15, 15, 23, 27, 23, 23, 27, 27, 31, 31, 39, 39, 39, 47, 59, 47, 109, 47, 55, 59, 55, 55, 118, 59, 121, 59, 124, 63, 125, 63, 126, 71, 71, 71, 79, 91, 79, 109, 79, 87, 91, 87, 87, 118, 91, 121, 91, 124, 95, 125, 95, 126, 103, 103, 109, 103, 118, 109, 121, 111, 123, 109, 124, 111, 126, 121, 118, 119, 123, 118, 124, 119, 125, 121, 124, 123, 126]
def r2sG : List Nat := [3, 5, 6, 11, 11, 13, 14, 19, 19, 21, 22, 25, 26, 29, 30, 35, 37, 38, 43, 43, 45, 45, 46, 51, 51, 53, 54, 54, 57, 57, 58, 60, 61, 61, 62, 62, 67, 69, 70, 75, 75, 77, 77, 78, 83, 83, 85, 86, 86, 89, 89, 90, 92, 93, 93, 94, 94, 99, 101, 101, 102, 102, 105, 105, 107, 107, 108, 108, 110, 110, 113, 114, 115, 115, 116, 116, 117, 117, 120, 120, 122, 122]
def mpG : Nat := 0x3ffffffffffffffffffff
def pool6G : List Nat := [69540872651523]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 130
  | 6 => 1029
  | 7 => 1750
  | 8 => 745
  | 9 => 41
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x7628cd0274a06663712da11b6e94dcd26b5515a267b52746676287995c9f5ecd57cffa0e552e23cc53bfb0275327102851b9151951695bc34d2bee384b7c74704b5d476f45cb59b744f7071844a40ff5430ca673426d13d5424bbd67404d964b3f0f2bc23f01fef93aa4eabe37cd675334f91ead34d98929341bf9fa310b184d308771ed2ed4cbe42dc3872b2c3bb7522b80e6222a9c9cf52a7d024d2866b28d22ead6ad225285af21a2f2382157796a1ff6ec451fcdf7f61f7871be1ea2b48a1c8b2fe018bd7b3117fd6c7b14d8f79014b2ab8e14407b9c12e520e412cd811f122c026210d1076c0cf8e6df0ae40bd309f0d8af09a56f280566f09302593a5d
  | 5, 1 => 0xf61d408af50c4303f3fd6466f2915305f2796b6ef0da280aef1326bfeef8e792eecc0b9fec2024e7eaecdc3ee840f586e521ce5ee2b34ca1e15aa7b2df9b1cf6deaec0fade79fd78dd224c9bdc1326dadc0e568fd82720b4cb8cecccc669981cc58e40b1c3b509cdc34e1bb9c22bc6fec163fd50c06e82c1be4c979db8c21f49b81b2b5bb4feab9db4ba6311b4191c68b2abc48ab20f3bfcacefc8c5a95a84c1a62c24fca5e549b3a158ec659d8aecad9c0e22189be1fb759b3521739a5e276e98893abb95a110738f6032268f2e38258d92e4a489e051ca891484d98795bdae86dd88b9867fa23e84db171981b0e5ab7b8ea91d79b02aa27829b47f77f6d942
  | 5, 2 => 0xfd74336df6c78a5c
  | 6, 0 => 0xd342cc50d311b290cf3183e0cec81100cb97e4b0c0d30cf0c04c1040bf020b40bb876f90b3dd0500b1fe2b00ab24e9a0ab1a3360a8297440a697bb2099ddd49093d431a0930785e08ddddc008680156085353ab0817708707847f01077a422e072a46e207206c69071e0bfd06cf5d160670eda106162ccc0601b023059283bd058caa36056edfb3055acda6053b79bf05232e7d04becb9e048d369f0488d1f50438412603ec8b84039d948c0360e3b2032333c1031861e1030282c602f83f7c02f582a202d8acf602c9967402af6bb202a7946602941f4d0235835e020fa0d401c960ac01bd7fac01b1e65201631036012cd39a00afc1160086150e006b03b9
  | 6, 1 => 0x1b8218a41b62355a1b39d8881b0f1c9a1b052c151ac8fae51ac69fd71a9d9e791a8e903b1a7b357a1a2adf891a0b4e87199173e4197e94bc197da61519513041191df4a8186fcbcd1823b28717fd6c7b17f6bf5a179660851774acc817240e9616bc51cc16b4ba5a16aa8aa6168b0583160c47d91544401b148d78c11444832613eddab913a754dd138a3631133958aa12ffbe82121a4dac11e9aa9d11b98e7311a20af3113e7b0e1102728d10f8d83310d2479f10baea5e10b3a2e0109ca4f6106d891d0fff8f710fc615a70fa9bf150f9600d90f887ec30f869be40f58fb9e0f30e7fd0f0afbba0ed3461e0eaaf6770e98fc150e6dd77a0e613dd10db5bbb8
  | 6, 2 => 0x2896356628808087281fa1fd27d20a7d27a7b824279819c3277c913e2767dc9d275e69d927440c17272b530d2702d7d12643848225f7fe0225f06eca25f0273b25d7574e25c7c02525a0b57425971ad82586c1fc257f77cc257c740c24ef298e24e17d9224a151262476e792241bee93237783242350acc52323a8702216ec2821f67b2221c52bb321b7eb772142b985211aed1d20cdd0dc20c8cbd520c376242071226f203cbf321fb1cf201f94a1201f7661611f2ce4c81f076ded1e4cb58e1e4a4d4a1e48b8e81e36841f1e1af9fd1e0f24bc1e0081cd1d689a541d03ee5e1cb84fd21c87a51e1c7c5fa71c7827cf1c6fd8af1c60a8831baa7ee41b8b5dd8
  | 6, 3 => 0x368d1464367d8b8735fe869e35da444a354c76e2351a72a834cf9f0a349cb6fa348ae74d347ab2f734679069343bb2bb336280993317f7d332a135323238d29a3226b56431e84b7f31dd68f8319bfea6318ffbfa3184c2c2317663053101134630e841ff30d6b87e30b88be13098f5c4306cabac306c79602f971b462f67bec12f5f54532f2dd0c12f20a0ae2f0ea8982f0a58c72ebf94a22ea618c52e6ca4222e3fdbbf2dfece2e2d8949362d63b42a2ce9a48e2ce616dd2ca652f92c6c52122c0753bf2be5a29a2b985bee2b2c9f812af07ad72ac7bcee2a9c24fc2a734c132a4787b029caa8c729b6152c299bc1e0298406a92965f15d29426e6f28a69e0e
  | 6, 4 => 0x44d2d6fd44cbc3dd44c9c44844786ef443bc0f64436f75aa433f8f5b42f3af2642cc36834291294742540ab5421522194202df0441eed2a141e9ba9a41e65bcc41b06509416e0976415a9cea40f3a79c4033685a3fe5c7823fc4d69e3f9ca87d3f90ec423f6324a93f56eee53f15dcad3f10471a3e93c7873e1ba72f3defa02a3de078673dd5b58d3d923ca33d6e27f13d63f4443d50f8183cb27dbe3c89f0e23c597ae23c4a03b63c4832b93c0d1a943b9f7e953b738abf3b643e2b3a7d0ead3a2621cf39ddb5ff39ad5acf399e1cfe3915abaa38e55be838c7a40738888e36386e5ce6381a973837a31b8837681ecc376173103748d6323701c37136a36054
  | 6, 5 => 0x54629bfb5421aae9535760ef534715ec5320a4b752ec261b52906bdc527e506c527554e6524bda18521613a051cdb86d51720bdb5163568f5115dcff50cc37c5507aa7e550677be15065169d502e0cca4fe485244fbcba724f8dbb724f87bac64f60bccf4eedf5c44ed9f8114de7c6134d8706c24d56abab4d1535854cf16d7c4cadf89f4c81ab074c610e304c23f54a4bf983ee4bbc71304b67f12c4af5305c4a722e714a6292014a219f004a1d9525499b44b349048f0148d8e97f48572a6e482740ee48262d6b471ebebc470efce646d5475546b10fdf4668d6f546475a70462d74984624709c4610a9bd45bf3ed74576b8a04513a14a44fdc66144d62107
  | 6, 6 => 0x64cf586264811624636591d6630f23b962b7794d62b25b2d62b02f1d62acbaf6625cc47f612cc70360c8c4dc606cc77a6064d932604892315f9bf2105f233d8d5ef5fd935edf44a65ec6bc015ec04c755e3c43475e17ab7b5e116cb25e0cd01e5deee5165db240f05d93c5815d576ae95d1d13925be667b05bdf14d55bcd175f5b905c8f5b14e26a5af58b1b5ab6fbef5a62bf3559f396fa59ab4a7f59584a66594311d4593f708959347eaf591270ca5904f48358bafbc9583f8e0b582783c157b1849557803abd56e49ed756b1ad915661f319564b8a375645291155f9511255ec9b2f55e83f5c55314156551a406f54da330654d88d0a54c3c239547156cb
  | 6, 7 => 0x7633127f75904616755a676a754b4e89753732977480d26174798d837423543f735ea56f731684ea72f5201172f11f1472959579725e0c2b71ddd57b71bbf403706551ce7050d2d27028dd3a7009635a6fcd14496fb75bf16f88d2306f7b06c06f6c7b246f016fce6e95811f6e94dcd26e43a4146e05709f6df075e66dcd3e636db3d9026d92e30d6cfddea16cc0946c6c389f056c088ea76bd851816bad959e6b2f69f86aec27d36add3b976ac8ced66a1bd8e96a057eeb69cf7b12690ecfbc6874727c67bd7f8a67a5e6f566d9b36266a70fde6696a8ae668b8ce5665c517e66508f6d66085dac65ebc4d765dc076665d0ae1765ac73b9656838eb64d86f75
  | 6, 8 => 0x85b45b0b857b9c228560bb398543cce3847500978459ee6b843fb43783fb3bcc835e2be9834447fe833e8ce2830d782582cfb29e8297d4de827dbd8a81a9f903814707f281379a0281272276805918c4802c65477fd94d997fca813e7fab6b787f2756ce7e92f06a7e5b0c067e401d777e12507c7dec907d7dcdcce47d7b225a7d6e5c717d5bb3d47d5aaca17ce9e6ff7bdd03eb7b6669c47b41f2e17b1f066d7b10bc017b066cde7b0339b87a83b5ca7a7146f27a5bfe027a57d5bc7a2f36a779d5541579b43551793d7e127920ee44791dac28791a8205791661f878ec988378c1e33777ab05ef779eac867775efbd775f72ef7711aa1676d3090f7691ff9f
  | 6, 9 => 0x94aa63b29472c53b942a3acf9428f38b93d8dfae93ac8d0193a393de936c0a939331ad85932e684f9307f27792ad63ab9283f14e91cb358b916c9fb99136339690ad4c6a90997481909856a5907ba3329046f5c38f77421f8f41f3568f3201698f1a93cf8ea22fb98e1bfe1e8d8322688d4707dc8cf978fa8c7d95ee8c763d158c52fad78bb181648b860bc28b6942518b5df2928b2172ee8ab7be138a3d44928a1cd4e289d365b989a5c8f2896ce1d3894a5ce8890fa59988efdf26887d42da88772bb98870bbf788507619883824ce8827df7e87c804138762c913870090fd86f43d9586c2779986aee1ff8691f8fa8688ba40867eaf3d8651b4f286334724
  | 6, 10 => 0xa4da9a3fa41e37f7a3c8a0fda3bf9551a3a35a1da307d18aa3017652a2dc6ff0a2b3650ba21d1ca1a1bdea7ca1b4092ba16828f6a15bd721a158f0a7a11df0eea0b0d3a3a01197789fc4467d9f7dd0a59ee1599f9e656d859e5d7e549e22169f9df7c0af9dd820e99dc7c5f09d9d7ecb9d3ec18d9c8cb01b9c58ae029c29b4289bdd9ce19bda2ff19bc9becd9bad0aa19b8ff4dd9b3521739b1a2b409aa0f1cd9a6e031d99fbea7f99ad0317998d259398bb812998893abb9801fc1297ec637e9785756a977b8e519747a81b971e0eec9710689496e94ce196de4ca1968b6ca0968901b7966320af962613dc95e52f6395932e60956b0c03952ad2ba95005006
  | 6, 11 => 0xb4045de0b3e1c87cb3d95f41b3d276a7b3aee696b3831b4db382fc1bb36c904fb32ef2cdb2f3ad8ab2f30387b2c55813b2b15729b29925beb25736a1b249f767b137b0d4b0e481ceb0ce5a43b0b244afb0a15210b09f5fa0b0573ebeb0473c3bb028ec3ab0248245afe3ff80af9e019daf8f2243af80f5e2af7ea173af6dfe6caf521dbcaf4e3146aedbf5b1ae780740ad9ec1f1ad73c1efad4f6b6faccef204acbcc923ac7c2f9fac493138abc54376ab745b65ab444898ab053593aad5ffa6aa80b71aa920d75ca91c9538a9100531a82ff4ffa828f032a824b02da75b7bdfa716f576a6fe8980a6924db9a6004f3ea5b1cd35a51ddf47a4ef33b6a4e5d2b4
  | 6, 12 => 0xc48cc85bc48832a8c480ffb8c41ef55ec3b5ce56c37f35adc379c5d1c3756400c3036550c2fbd063c2f1886bc2ce3fb5c25236dbc1da8e40c1c788b6c1a5b7e8c18e893ec12bf31dc09bc830c091c10dc07b5541c0577e98c052b854bfcb5c21bfa3d891bfa2faf0bf4f69d4bf2435efbdb0f520bd4ddb6fbd3b5d73bd1436fcbcf7ae43bcdf6259bcd2b93dbca5d0babc784f37bb70d4c8bb5e0f4bbb1b2a82baa4c409baa05b8bba1a05bcb9d9d602b9d466c9b9bc9bd7b9b3c0fab98f7682b97eecebb96a04ebb9630ac3b8b9f40ab8430034b81c91c8b71ab90ab71768d9b6d29186b5a2f0f6b4d1172ab4c3b12fb480865bb4692a53b4194874b412ad36
  | 6, 13 => 0xd690940ed68d42f2d66da984d6476fadd5d3ecbfd5cf0731d5627ce9d4e9965bd4ac45a2d4597c52d42dfdecd3b2f697d3abac67d36beda5d33bd4e3d30c9655d229da96d20030acd1d707a3d1d6177dd1b446ecd05f1fa0d01d8776d018ce6acfd67152ceadbe3ace9d570ace4d65bdcdf7d842cdf5c95dcdf08e12cdd62be9cdd1f806cd723fb6cd3cc00ecd13c44cccf773b8ccda3843cca18b00cc74049bcb69d63dcabe27a9ca7db7bbca549a3bc9ea0b94c99d2081c9886a33c963873dc9439cb4c931e0fcc8f29fe5c8e238b5c88cd52fc7fefd67c78cb91cc6ad6f16c66b6c2fc618da37c5b8eb7ac5b46421c5a7e30ac55e1945c55896cfc5030954
  | 6, 14 => 0xe9c52554e806b6f7e704dad0e6c5527be659b220e646cbd3e6304799e5750acde521ce5ee508611de41d46eee40244c7e39d32fae3406b1ee3039cc0e2fb9ed7e2e6231ae2b2365ae2973815e28117cfe27e3441e2587047e2417019e1e52835e1ba2d62e1b2e84ae1442c6ee1245a84e0932f12e0516276dfb9ec78df4548b4df01642adec754ecdeaf5dbcde516153ddd3b8e9dced9adedc6b0f61dc48a633dc0e15e5dc036b72dbe82565dbbec9aadba7e040db909818db890e19db693c2fdb24b0efdb0d733edb048e4fdac8e7a1da852839d9e56888d9d0bc27d99e4a44d9896553d865f1cdd82ee684d80beac3d80a8404d7df9a49d79225f8d6efc5cf
  | 6, 15 => 0xfd74336dfd71ba5ffc1ede54fb872a2cfaf69d69fada9b84facbe26efaa60c9afa8dba71fa825d2cfa6c14c4fa5556c0fa4eb206fa2080daf9fe9f62f9bd740ff9a14e87f97d6bddf9514f74f950c237f8532cd0f8342776f7b69c0af7757798f7288feaf70cbbedf5f81d08f50fd484f4e493b4f496434ff459a933f447bdcff3afcb6ff387d490f377b873f36e7ba3f33bf45bf33b6e38f29418e5f201ce7bf1bfe053f1b13dacf1a2a29df18eaadbf13becd1f12d3e07f0cf578cf0239a47ef8b18e3ee9e8adeee5a6b9aedb7eab4edb64080edaf7b7aecf4d4e2ec446ae6ec1068cdebc8c97ceba7f243eaf73b02eac2555bea79ea81ea2cd1fae9c6aa9c
  | 6, 16 => 0xff1bacc1fef9cb49fed3f6a6feb45bfefe6ce9d2
  | 7, 0 => 0x63039cd061fa5300606e957060460e005d95f5205bbb0bd05a04d1b0596c05b0587632c057f31cc05494b2905386cf7052a474c04efe59204d04f7504c274a20487a6ce046a1f110468fef0045ad59204597f0c041113fe0403415803d149050387ae64037b89870375200303652a72034602490333febc030d8b330307533202f6ee5302e8ced502d6b59702c3a51a02bad92c02a8b17402a3fdd302a1e78b02941f4d027a56cc023627df0232ae4b022e3e3c0220a75201c0a2e7019b0ddb0193db8c0143d5b70140fda8012a05b80120fe3f0115f741010daddf00ef0bbb00e3454100ddacaa00dcd76100dc95e300afc116005db2ab003debbf002734cd
  | 7, 1 => 0xd0c48db0cfefdb80cd661dd0c7135af0c52c6710c51f0e90c50b1400c1417e00bda75390bc4e2d70bbf7f350ba8322e0ba50d430b802fe30b6203410b5aefaf0b54e87e0b4468b70b3dd0500b39e2650b1c73410afbdab80af8e8360af6a3730ae0fbde0ab9e5720a924d050a6e173a0a6cb8d80a43a2c80a35e04f0a15f3e709eba81c09deeaa409d1cbb009892e360983d093097f3202094c06750934966c08ef1d1108c240fe08b20ca808a3ed2a0891d3ec08730c6c0863fbfc083ba97a07c4f17b07986884079692ee078cb0ec0754c317074f518406fe7dbd06e7c49e06e6a5af06e6829306cb4f90069a088d0679547206702c4b065e0f150630f1ee
  | 7, 2 => 0x1508e6ce14e5f05114d507d9146ac20b144725c4138e48961388bc5a137d159a1354ee36134d365e1339c75f12ffbe8212e2719812d4184f12cb213812925420127d7552125300e0124ca798122f385d122445001217d2181214aa7c120f8e56120d0f3e11e46d5611cefff111a581a2119b4df5118277eb117bdad91175bf5d115fcf35115b5b5611113fdd10ffd79210ffcc9c10ba723d10b6f90d1090d493108e28961053cb461019c3b40faae4700fa412380fa26a3a0f64ec490f5e5ebb0f3ee9040f2ad1fc0f1eb6170eb4685e0e470e660e3bf39d0e18e35e0e150fb00da3488a0d7cbf100d69f8b30d4d055b0d46f84d0d31dab00d1cb5990d0e50d8
  | 7, 3 => 0x1c463f541c39af881c1b4f211bf5e1041be5404a1bbca6341baba08a1b97787d1b56186d1b4519ec1b28d0711b052c151aefe2661ae869901abab8251aa030a61a9034131a8af6b41a683ad21a679d631a64ce491a48036e1a35a33b1a0c9c1e1a09938a19f6988819c15bb2199cc2f1195bc1fb195605b019352012190ee44f190a30ae19011df918a9740017f3691517e67a6017caacab17aac0af1776e90c1762a7961736f92e1731e4aa172523e51720c066171fe5ec16fa6d0e168b6466166ec128166030cc164c7bca1633c682161db57d161b96de160187df15e7beba15a563271589b7d515798c011555a77d154dc042152fb4ee152b014d151e4960
  | 7, 4 => 0x22296db422230777221f1fc421e5623521c76e4921c5487121be607321af3d44219b2b342174f911215296d220e5525020d44a1520b904b820b2e49620a3c296209de1762086e9f02081899f2080df252071226f206a9523205b4efb2014f6c6200418632003596b1fcdfbc71fc053ec1f7df99e1f470b361f3b29621f1124051f0cb2be1ef9bdd61ed7b4ba1ec9a6f71ebb6f221ea0b5f01e9b1b5a1e99ebb21e7e86c31e54eed61e3ac1071e2997161e0e51b91dedea371d7c6f7e1d3c2d0e1d2104111d1dc5eb1d1043301ceaccc41cd9793b1cc6228b1cc2a90c1caf01861c93e7991c91f30e1c8e841f1c7d8b481c71e4881c5f6c3a1c5e9a9f1c546199
  | 7, 5 => 0x29689b072965f15d29519a20293cc1c129118cb7290ee1cc29019fa529018c1128e7344628c747de28c61b1628c5b6cf2899f5ac2810bb4f27a7b824278b7ca5278066c62771ba3f276f1f132763609f2757fe68274327e327237fcc270cd9d126c7c58d26bde4b626b2e5db265d7657264d6d51260fbfd426089d152604191425db793625c4919625a9658c2586c1fc257f77cc254d36b0254293f1252bac0a24fab26f24f900b824b20196249ed5922465667b244f71252433e8d7241bded524115f1d23f4142323e9e27623daaaca23af9e4323ad2b28239816802373e94e23283cb8231151c222b6e41b228a465f22853e742282ec06227a4abb224177ba
  | 7, 6 => 0x304c1ebc3001a8bf2fa98a592f89bf642f805ca22f3605002f2ce4cc2f0fa6db2ed47f692ed4457d2ecfcbc82eb07afe2ea2529b2e8ec48a2e71887d2e67e3522e50538c2e3762df2e2af0ab2dcfde942db79fec2da475572d920e5c2d8fa4172d6bd8602d6203c12d1208c42cf53b742cf2557a2ce8e3042cc663a72cad37412cabf4402ca698f22c9859aa2c8ff57a2c76e7bc2c6d3d172c5edd722c4f9a012c0e463f2bf18d352befeab02bb7946e2b6264c42b57f9062b30777a2b0b97d62ae907422adea7142adc9d852ac2dbb12a9d14172a994cca2a90604b2a794e062a5c92ff2a5397032a23f4e02a11350a29eeef3529e3487529cea10f29cb78c5
  | 7, 7 => 0x3748d63236e9b4de36ceaf8036b48a063698b3b8367e9fd2367e3a47366f70bd365e1ee83644ce5d364427f83642754e361da6be35a6f5cd35a6c920359f331e357a4084356f1f9535249bc935001e8d34fed57434e65c2334e0aa4c34cde01c34bc014134a4212b349c32e3347febe2347f781b34387a593405527233ecd5cf33d34bc133ad2bb433a43e17335a973e3354c9513334c9633317f7d33315346132fe15b232f825e932f7a62632b4b59d329c5cf8328181fc3261b74732574ada322d21fd31cb1f3231a7810e314ac5e8311bb387310b903a3101204b30f8a76830ed730b30df926030c1874830be6335308909a3306a8434306435cb305d900f
  | 7, 8 => 0x3e6f889b3e4e453f3e46ae923e43a00d3e191ae13e0d8eb23e02b9c43df1af803dd5b58d3dcbf2433dbba2f33db2c7903db0d02f3dab0aa53da1925e3d7fd1de3d730cac3d6d90453d57ec1e3d46296d3d3515db3cfa21603cc098e13cb5a1803cacf7b63cabcc2d3c97ee463c763adf3c4114ac3c26095c3bdd40a63bce382f3ba8c6cc3ba030c93b8c582e3b8a2cb03ad75e5c3a87e91e3a73dc373a6dfa2b3a6d5d793a3fb75d3a2dbecb3a1361173a12801f39f93b3939f398ae39db851439cd456f398c0966394b6333390fc92638fb0ef5386169bc3852705d3825b034381e1c90381a973837e546ce37cf6c4c37c9976b378bfa4237612beb375cb240
  | 7, 9 => 0x468c55ec4654d3a6462d74984624709c45ca22f3459768704577488745553f88454af11c4513974944ce162d44bf3d66449cab7f449af04b4481271c446036eb442f350e44145b0044046dfa43eeb5a24386065c436738a24361a93f43228db943028fb842e5da0542cc3683428ebcaa428bfec1427afdc54270bfd54257c010422ede0a421dfd1941e127b141dca50e41d6b5b3419e397041929f4341473f4b4135385240ce6aa140cb0ceb40ad6c874081736e406ff8b6406732c94062af314054792340383abf400fab323fc732ad3fac57df3f8258e83f66c3a93f47fbeb3f3de41c3f3724523f1495483f0ca2f23f0028873edfd1f63e9be7033e7890af
  | 7, 10 => 0x4d8706c24d5c25f24d51dbb64d4a38974d25200d4d23f2344d0d4c4c4d03813e4d005ddb4ce77ec74cd092494cbf4ce24cbe08404cb4c2454cb138e54ca055284c30b8a94c09e2b04bd606374bad496e4b96cca04b7e4d8d4b4903c74b34e9344b2f01524b22341c4b1d86784ae689424ad973d74ac5b9a74a6b854d49f55fe149dd75b749b6557e4991c11b4982a83a4955a030493c1125493567744926c53148f275d848eba98648d5c49448d1af4748a6f85548a0f85a48a074f0487ec6cf485aadf048471d1647f53279477c226b47690df2474304bb473b7d80472c79c24729f319472878c54720de2747025da046ec67b746ccef2a46c6d52446b2b09c
  | 7, 11 => 0x55e5f96d55dbf12855cf86e75589ecdf557e61a3556ef3b35566bf4a55530b18553e767b550f807654ff352254faa8fe54c5c3a154beefa754ace16d549be3295497707f549402fa5491e199549072755476faa35473c18d542b245f53e7fa8453e2c52953679f5452b0a2c6529265b75249aa2d5249152a520526955204c04351f28b0951ca9382519206525143c95d51231ff2512140b050cdb20c5094922c5093f1a6505711a45020d2d35014689250145d9c4fd24aa64fcece8a4fbba4124faeb4754f9dc3754f95f2914f919e404f56601e4f4815b24f4585c44f3dc68f4eb8a3384e70e11d4e6690584e41fe464e135ba84e0cadc64e090db84deb8f02
  | 7, 12 => 0x5ddd22a35dad683d5da43b845d95d3115d81b6995d3e28165d35ef435d2d07ff5d2738d75d2039a05ca815a85c81875f5c6f7e7f5c5f392f5bff5dc45bc0aead5b7434a75b73dee65b699d8e5b5cc80e5b2b97465b0922fe5af9d14a5ae63bb05acaf7bb5aad26cf5a77b88f5a6aa0d55a659f515a25d2055a2377435a04736659ebb4bc59e5fb1259c7dc1a59b2f5d359a14a02598bd127598518ea59584a66595358c6594906f5589dbf2d58990b0c588dd5fc57d06a2457bfedd65795859a57725e565744d1d6573eac6457378140572d880a57070c4f56fee7b256e87ad456cf2e8f56b5173b56a3a95e566a8815565b723356358a2355eca32755e8acb9
  | 7, 13 => 0x6667be1c665ca405664bf56966411bde66028f3c65a3f96a65a24d6f653b971b6521474264f4f2ac64e4a61b64cfb05664b2fce3647e4f74647e3e5264598769642b931f63d7187c63bd10f563a1f5bd63794d07636474a06351ed806320b5a862ccf2c462c734b96297adce623d36c2621c3cdc61fb1c5661c56d4a61ba7c19617e618d617bcd02613e3289612f52fc612cc70361037f3a60fee28360e0559460ce5c8860bae77760b4ef9f60ad96c660a07d9a60927ba8606cc77a601628c45fe8db155fde95985fbf91bb5fbd65735f93d1ef5f5fcfd65f58cc9f5f3bf76f5f1afd275ec04c755e5d378e5e542e935e2745f25e1180a65e0501665de39be7
  | 7, 14 => 0x6dd9501e6dd6932a6dc9ac696d8785876d4734366d342a496cf2dada6cf2899a6cec79236cc450a06cc0946c6cb60a406c908d566c8a5b1b6c8419c36c3955c36c17c25a6bdbbe3f6bbf35cb6bb2e8026b7f01cc6b47c2456b3497676b050e876ac0a9766ac05b686a91573a6a78a4486a5e80fa6a5d6d8d6a49b3856a395ca76a1c891469b5203f699e78106983ba136975075f6948782d6937a9b769374aad6923dec7690ac49369026d6f68e6710468e1bd63686eb7e9684b71446810395f67e2b50067daed8f67aa055767a36444676c9ae6676907366742df22673f4c28672cb02266fc8cd366f34cfd66d86ad566b227d966a7d9e9668ae6a36681a9d2
  | 7, 15 => 0x77fcaf7477f6ef0277e2233277dab3ce77d838fe779190027787a82f775476d5773116797713c9a176efd18a76ba1dcf765476527615802175eb62dc75b65fd375ae762f759330d275904a58758df98c75627b47754b4e8974e82d547449cec27425d9a573b23a4973a42ebe73732c9f732662377318b350731684ea72e38dfd72376250722f1a607221dcf2721d79f571f6dcf071d819767199e6aa711ad69b711a2d0a711359aa70e4ef6a70c409cc70abd6ca709007b3708c04e0706a9f6170303bef702d52ec7014f6927001187e6fc74e8e6f6c7b246e94f23d6e43a4146e3c478b6e3942c26e3588916e21c6c16e1219f96de910696de45cc86ddd217a
  | 7, 16 => 0x805cd3f88059dc058042de6c80427f47801ec1787f7840bc7f7740317f69df247f35dd0b7f172dab7f0d5c5f7eed86c67eed36297eea365f7ecef0c17ec91b4f7ebd748f7ea282027e738c597e4275977e401d777e1cc0b37e0913087e01dd267db170977d7f39fa7d58310d7d475ee27d0f952a7cec7fbe7cea26557c6e9b6d7c67fb8d7c674eb07c5b9f9b7bc7bc8f7ba106727b9d41f87b92d5907b7efc907b6994847b4e4f277b49d2327b35e3317b0a9fac7b066cde7aec5a447ac180037a9ebdb07a6d83e779a5d5e27959983a795538f87954322b793b496e79372d63791b54cc7911f3f079064dd078c803d5788757427860121e785591a878028833
  | 7, 17 => 0x896d394c890870db88d8404188b7e00c8895bfa088772bb9885e78c28850a225884a06e7882b0cf98827df7e8817f35d87f88d8e87ef607b87e6404787d8f01a87d2520387c3bfaf87b38bf18793ea2f86ee3e0d86d07f6f86a21798868e90528685351f86815118867a1a8b864e7e5c8645f25585fa301985c8c0fd85c40c29856ed5b285636a5b85325e8684a27a66848439a4847892e4847500978473cb7e846045eb843582ac841b593184137f5d83fb3bcc83e1293283d8973a83d55b4e83c67bf483c1538f8389776d83631c42835a6a958352236783134f6282bf811b82af60f181b76d4381ab1ba0817e0fa6816145a2815d8ac98144361a80c34b05
  | 7, 18 => 0x92165aca91e52f6b91b0050d91945fd9918535209172b72491728ba3916c9fb99155f43b91528d1f914b90ad91499f6e9146e300912954ac910829c590faa97290e0391b90c6b33c9082f2e68ff38e718fe15a178fa980f28f9568fc8f8981228f41f3568ef59ee78ed7b53c8e6278b68e40b9f28e1bfe1e8e112fb38e0bc07a8e06000a8df3f5888deb1aab8dd0d5ac8dc6d0338db32eaf8da29a078da15e9c8d8d70588d735dbe8d72b94a8d65fecd8d2871c08cd964bb8cab29c18ca745268c53eb798bfecba98bec974f8bc764138bb181648b72b5978b4ec28a8b0b9cb98af816178aa0bab08a4e688e89e4be1f89da4aa789d95f7a89c6a16e89bbbab3
  | 7, 19 => 0x9bc3ee259bc3777d9bafd1fb9b1bf0599aeb25989a948d5a9a5ced4f9a552cae9a1ae87b99a96ef6999572f6998ff080993a630598d6290598c4220c98b221ed98aa817598944927983ad67198385b879808571b97f0b82f97ed280797ea69ab97cbfc2897c1361e97b68f5e97ae463397acbdb197a86fe0979656a2976b33d5973959dc97332a149731ec2a9675c10496730f79966ebbb0963e113b95fee26795738f3a9568c738954fec4a9535239c9507528094b35c5a94936fa6948a12059467848594448b3a9434200c93da54a193c63ddc93c53f1393ab894c938c29849386c385932e684f92d4ce4892cbdb9a9268b5fe9262083a924d38c6923c4a42
  | 7, 20 => 0xa58839a3a579f612a56e1dc0a500cfbca4d55030a4a55840a49c5cbaa482bdcda454e127a450281ba430f19da40dcb03a40ceea2a3c96ecda3af0e4da2d4b0bba25e0fa1a23c6f93a21f9a4da21f608aa20951b7a1fba93ea1d8e872a1a99967a17cfcbda17419bfa16bde93a1588327a12ecd69a11191f4a0aa0458a09d3ecea0677c75a0582b6ba0336302a0188c7c9ffc60369fd36c279fb8a1369f90ad3d9f45b1679f2bd3a79ef5815a9eb96a409e2165459df9b9119df7c0af9df371749dbfc3e49d98cdd79d693aad9d1992669cf785229ced0a7f9cc42ee09ca0039b9c8cb01b9c80f8729c5b34789c58ae029c542b6c9c33d8059c122b1a9bc412cd
  | 7, 21 => 0xb0571988b04be47db0460b44b01a02b1b015eceab0121dedaff6235bafdf39f1afc067caafa095e0af5c0aa0af44ccefaf304ad2ae1cc239ae15a6bbae150c0fae0ea2bbadc0bf04ad721199accea3c8ac9d4b7eac65e7a8ac22ecb4ac2248a1ac16f3faab293c15aafa63baaad5ffa6aa9eaedaaa7ec95eaa2f735aaa1d5a1caa0b4670a9f25c5fa9f2199da9c144a7a999d69aa94deda7a934513da920f00ca8e39f53a8d2b317a890d603a8554580a82d85d9a7a9132fa7a3524ca7a34756a7732e94a769f764a74c6600a73a8aafa6c603d9a6c33ed8a6adfe6ba67f828ca64be314a6478cf2a63c8314a63b7be4a6132cfea610798ba5fa450da5b77e8b
  | 7, 22 => 0xbd3b5d73bd132fa7bcfb3ac6bcd7ca90bbf1e2afbbe8538dbbdf3fccbbc864ccbb472c06bace1b3bba886b28ba7e2584ba269788b9d141deb94be876b945d1cfb8c27f5eb884fbd4b81ef06eb8160f6db7c6c564b7c2526eb777c4cfb73af671b732f888b720f2d4b7103733b70a75a9b6b87180b68ef664b684e97cb678c9cab6491caeb643162fb5f18713b5a4d64fb57b861fb55bb435b53d267fb517178fb4e631c2b4d1172ab4ca88c3b4b220f1b480865bb45ec901b4430ea5b4236763b4162389b38e477eb358224fb3540f91b33afd41b338bddbb33107d2b3031e61b2933298b2073419b1a7239cb11cd10cb0d214c4b0ce5a43b0a26912b07fffe4
  | 7, 23 => 0xca5b08ebca33dd83ca064b77c9f764f9c9714e87c952a32ec9472e35c923fadcc91bed65c90becf6c8f81b64c8e5757bc89102e4c87f1780c7bf2e41c7a5d554c797e1a9c6bd4c63c639282cc5f73a04c5ed85c4c5d9fc4ec5c6048cc59b4121c5734682c571303ac56497b8c548aaaec5464492c5321e52c526a1a9c51ee278c506b13dc48cc85bc47bd996c45af3f8c4533a5ac3b6e2eac352df34c33afd29c313fc70c2de1d02c2d5e48fc2991ab9c2887b7cc1ef4465c1e6d52bc1875085c13e1dadc1322c55c09caa35c07bc497c047c27ec000232dbf79b86abf6b8354bf5a0d45bf2e94b3bf07bd26befef43fbe8e421abe642babbe31eb63bdeb8dbf
  | 7, 24 => 0xdb77d4aedb57c61adb5565aeda6a1179da4d867dda39067ed9baf25ad8f42eced8ef104cd8c49050d8c02ba6d8590084d832d139d81d304dd7cfae28d7cc6cd8d7581c35d74bea42d74b9fccd72e01d5d6580509d64c5e49d606e056d5f4d95dd5cf0731d59a69e7d4f474f5d4e9965bd4e71ac7d4df1a76d4a25d6ad4191bdad3ed3d77d39f7301d39c51fed36beda5d275bea4d22da76ad20030acd1a91410d175428bd1154594d0563805d038fc84cf853bfccee3608fceb9b6ddcea4fd8dce9ad434ce8cb071ce860bb7ce7c4248ce44f224ce3d799ccd88a925cceb1c57ccda3843ccab5ddbcc6544b9cbf7ce0dcbedf5bbcbacd149cba8a419cb5fe99b
  | 7, 25 => 0xea0f4fb6ea05a5dce9fc5596e9d2a346e97b99cce88de3d0e88699a0e87bdcd7e82a59d2e811dca0e7db7566e7b4d614e73c929de6bf5b85e646cbd3e63720efe62cb939e626767be621044ee5d3c32de575d4bfe5714e56e53031e4e501a304e4fc5cefe4ddcd2ce4d3fea7e497e09be43c8352e418f7b3e3fc4605e3cd5a8ae388ab73e3784443e3406b1ee30a9fcfe2e25028e2989782e28117cfe1bc7979e123dac1e110abd7e10a09b6e105cccee094fae2df9914e2df752a01df5e4e3fdea0d563de516153ddba3b5ddd88e2bcdd749ccbdd4a099fdd396f64dd258739dd148aa8dcf2a930dc9f5b07dc9441efdc45a1c7dbaedd89db7f1ededb797324
  | 7, 26 => 0xfa2f57b3fa2780ecfa0eb0fff928a4a0f8eac0dbf877473af7d7e73cf7aedcd5f78b49f0f771dbe4f75b0221f71f96f7f6d49b21f6b3148cf61f19a7f61b8e6df5ff47bdf5fc8564f5a37eccf55246cef4b8e350f4ad9841f4a87c20f3e928d1f387d490f33ec79ef33bf45bf2840f3ff19ff405f13becd1f0efa983f0ca90eaf0b3b958f0af8180f0980234f08c4f92f033d5b2efca6e0bef91f46def5e454cef24cd55eefdf988eee3184eeed4f82aeeac80c7ee30475aee19583cedceb31bedb1d2a7ed8889f2ed299e1ceca7257eec7a79daec6d1331ec5b0c38ebe7d78eebc309c6eaf3ab7deaccdd70eaaed9f8ea73423cea5d1f36ea5a724fea3f3065
  | 7, 27 => 0xffcfb59fff2a4eaffefeb5c1fecc8879feb807d6fe58cc20fdb35663fd6f3f48fd57a7c5fcfd077afc937bcbfc6e32e1fbdf11d5fbb12f74fb7b65c8fb3a3182fb21b90cfb1c4510fb10314dfa7ade33fa68b696fa4ff806
  | 8, 0 => 0xf0eb80d0ebf39420e0815b50d82bce40d3268a60c773f860c5d09e50c51f0e90bec28f30ba50d430b0609310af6a3730ab35a530a924d050a7c280e0a7b81a90a79ceff0a6e173a0a1fa6d609de22d109d68ccf09bf261d09b19a3509961dd309362f25090539cd08f35af207db97c807c4f17b078c2302074f5184072f7f9a06d3b6a9069910f8066678db0630f1ee05dedabf0542e9eb053879fc04c0635404a55b4403b7b653039fa6b50335e21d030b9f2e02c61e3b029f3d03024505f00207384501dbcf0801b0745001556713012c952501203cb50115f74100e490f200e34df100ddf2a300dcd76100cfb35b00c2c4c70028e6e600274461002734cd
  | 8, 1 => 0x1dedaf2f1dca0a4a1d7eda631d7c6f7e1d6cc1251d29cf891cf51ab41cca14431cb620801b7a5e6c1b5837d81b23c1681afe2ed51aea0a4d1a8a871e1a69146e1a64ce491a23b7671a017ca419d9378519cec22119629407194af0fa191da05119056fde18f6971718d249fc180f4c4a17beeb92179e925316fa6d0e168f19c1166637bb165c071915ecdf7b15d5932115c9f8f414e4c63814a557e0143b447a13e03d4013d5d67113b9b2991383d228137f559c13753dcd136e7e0313172ba712d340b412afea6012859ef0127e0843120d0f3e1203cd3d12034bf411f2fca411aa665d1149201a10fb98ac10cf47f7100673930fd78a7a0fc3b1df0f43a3cf
  | 8, 2 => 0x2eaf12402e5ad0f42e1d54c32dbc729b2d8fa4172d8ab2772ca599e42c54b4db2c11e6672c07c3d52b7606152b6edaf12b61d0852b1fd4852adb030f2a92cbe42a709c152a23fcd82a134ad929c1469029b35931299e18fb298a64c92946da27292cd5a028e43b1e28d33cda28c93b4a281f5435279ef90527700177263c19f42629e4ba2603f20d2591e646254a64ef25050bbd24bbdf5924582c842406283b23c8f7f123af9e4322a83ace227957f7224ab559224177ba2240676921eb7d352197367121746136213adaef211ed87820e0c95520d53b2f20d44a1520b2e496209a6c6e2073dbac20413c611f6c42e51f598dcd1f54e0291f233dd11f1de2f3
  | 8, 3 => 0x404f1c0b3ff68f7c3f6bf1183f3de41c3f3c68383ef803273eaffdf93e95daab3e70b6583e4e453f3e191ae13dd5d1c13dd5b58d3dbba2f33d5b38783d421e443c82caf53c5b53ff3c1a0eb13b7a38d33b6409d33ac240543ab903833a93fdb63a4ef6f63958a0f3392c4c5d38b59803381a9738379bce5137839df3375cae6736c21e233674907336703f893642754e362d840b360b263135758c3a353ad8eb351f28e73517af4534f241283415ef49340a2dc333ec113e3380ffa732f7a626321af598320ae77e31f8b32431e4c1ee31cd2cc2316d48f4316461b031579351310b903a30f8a76830c70ccf30be63352fa0f73f2f407caf2ee480802ecb0af8
  | 8, 4 => 0x547a381d53af9a6d53a138d5536d36bc53064a7252f4ce4052d9dbb352c7434052c2d72052b0a2c651e8ca4851b693ab5146eedb50a5f51e4fd860234fb656414f3dc68f4f23b3f54ef8d9b44ece85e74ea4dd984e41fe464ddd2f934d8b8bdc4c976bcf4c3c81fb4c197ce34b8bd0864b7de2204b1f15314999d4f84982a83a48c49ed04881287348729a87485d335648262bfc47aa8650479eb2bf475dbbe8473ca4804729fcca466ebc01462e36a1460f73274553225e455186bb454ab35b451c491b44bce07c44a1f9124464ac9d4273a13c426ce2424210a9cf41dca50e41bedf38419e3970416b83fa4129e34b4123d2d440fbaa5140c7e70740bb7374
  | 8, 5 => 0x668492776673a3f3661c891c65a9e55465a3f96a658d4dec6589e6d0657e3cb1653f837665386bc564fe0ced648b31c763c0dad363794d07632cf89862c0d36d623d59bb61c4ca0961aab76f619d587e615fcb7160e2837260de9ed75ffebdc45fe8db155faa0f485f42f66a5f0070025ed814615e46c38d5e10b92b5dfdfb1f5df314645d5d45e55d220a4f5cd9d4965ccd19515c99a7b05c5f392f5c4f4d0e5c09abb45b104e755ad971495ac2e8765abc8ed05ab1743c5a77b88f5a659f515a3189ca5975dd8458d9d41758afec95586cdc5d57897d18574bad0e5709eed656f6dacc56e4d518565b7233561ff84d55eec6f455b5695754faa4b65497707f
  | 8, 6 => 0x775fe21d7656ba3b763302ef76104223760a403575ae762f75a33844757c98e974b982d1748f851c7433b9e773effae773c806ee739aba4d73266237723112c2722f1a6071a4fca7712eded37124643070e4ef6a70c409cc709007b36ffb47d66ffad12e6fe72bac6f534a0a6ef191506ed8514c6ecbe70b6e9f6f316ddf9bf86dc9ac696d7021b16ce1db266ccba2d86c9dac1a6c7230226c6fb5386c3fb0cc6c21c35c6c0355d96be59fe46bdfc9916ba28d866b70b38d6b6945db6ab6de616aad1ab56aa6156169a020e9699e78106990f250698745fb696c7d4d690ac49368cac957687be4eb686b79bd67fd978d67c38335670c27f966a00faf66963696
  | 8, 7 => 0x8d7050208cf9d90f8cbc55858ca08ee28c564a1f8bfe1f158bf9ac1f8bd5dd3d8bc764138abc432d8a80765f8a31c075891d8b73890870db887fc3178817f35d878f7c00873a781286ca8c49863e8dca85096e75848e733984833e2e847d64f584515c62843582ac8379858d8335bccb8245fc6c81a96b4a815d8ac980f2af9380bf2f298059a2527f4e6f717f3218677f1449e07ed6088b7e66cd0b7e439ce07e29b6107e29734e7df89e587dbe67387cacc4a47c64df8a7be224367be06ce07ba151157b71e4607b6994847b4f81ea7b0410d47ae5581c7a915ed17a73dcc57a72d5957a4a86af7a0189a879eed83c7954322b78bbf1df78684b4e781bbe88
  | 8, 8 => 0xa8249728a7d6ccb2a7a3524ca7a34756a6478cf2a3bc95ada31aba40a2dc573ea2856c09a2685d91a1227608a11191f4a02f27bea01ea369a011c4b79fdffdca9f7083209e6b37349e3da5289e2ebeaa9d5b548d9d4346a79d31aa1e9d1ccf2c9b6022589b2729919af4a6149a24df759a1ae87b99a889eb9980045f995f26dd99563c299953801d98d6290598c4220c988a940b980b9786978a38e5973ed5bb971b78fa971576b396d0746a96bfd52d966ebbb095beaa369575775e94448b3a93ef512a936e5d7d931d62d0924c0e449222e77091ea82639132947790bb5efa904481bd9016997d8fe15a178fa980f28f7e85b78ebfc4d98e6174548d7d2b80
  | 8, 9 => 0xc3c94e1ec35c2706c31a71ffc2f82f95c267a10bc24a4dcbc2054b3fc0b1d38bc01f313fc004294ebffa6377bf043721beaa9bedbe91cc00be46a967be3cff8dbe33af47bdeb8dbfbc61b383bc493651bbec2fc5bb73ec4ebaf6b536ba926bc4ba7e2584ba6412eaba5dd02cb9dbbcf5b91526ddb873dd03b7f3667ab777c4cfb6c6f64cb6b87180b5f3d32ab5e96aa3b5416367b38e477eb36f1e86b359fd8cb3031e61b1c7f7b8b1c03c6db1b260fdb07cfb78afe6373aafb0ccd5aedf1bd4aec60e88adb40031ad2b887face34454ac905a35ac6a2aeaac0707d9ac03c689ab8343f3ab18fe74aa8f5ebaaa83b7faa920f00ca9167427a8d2b317a850758b
  | 8, 10 => 0xe60659a2e5b9d19ce5b3348ae4a5043de48b24f7e3ba066ae39c45fae3406b1ee1daa23be145aa89e052c65fe04b7191dfdc66f4df752a01df613bbddef13f23dcdb46dbdb1f1e4fda3e4308d9d7a6ccd980a4dad8bf007fd8a178c2d8a058a1d8590084d83ae811d7575791d7202886d6d9413cd6580509d64c5e49d5cf0731d57b2f68d5785759d5615f69d513ef94d4e71ac7d3360f72d303e22ad2ef6187d29025d1d22da76ad18f0176d134612bd0cad57cd0a58c92cf539ec1cee3608fceac2f17cd221a8cccda3843ccaea0ebcc9d3fa7cbc2a3a1cb56f0a8cb0bf4d2caea6e3dc9c5b1c5c95ae30ec8056c20c7bf2e41c5734682c4c3a943c401c7bc
  | 8, 11 => 0xff42f187fe1aa226fcfd74c7fcfd077afc481500fbdf11d5fbb7c077fb443382fb21b90cfa3b72c5f9305a69f886cad6f78b49f0f6d49b21f6b1a46cf65a6128f5fca222f4ea3e47f4a87c20f3b5534ff2d2750bf2721ab8f1551f9cf0fd7c3cf0fa02bdf0c94cbff08bbb4aee9ef714ee40ed3beb9a0147eb6e52dfea52f08fe9dc2280e9c11186e9b0e5b2e98519f3e955a311e90c618ae811dca0e7b46f4be61bc707
  | 9, 0 => 0xf4ea3e47ddcd7784cbc2a3a1c2f82f95be137c31b777c4cfb398956eac905a35aa83b7faa31aba40a11191f49222e770904481bd8fa980f285e9baae6aa6156163e0daa35c4f4d0e586cdc5d52b0a2c64d8b8bdc475dbbe84328eb013dd5d1c13d421e4436c21e2330be63352efa42272eaf12402a92cbe4227957f719d9378515d5932113753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000f0f00000f0f00000f0f00000cccccccccccccccccccccccccccccccc55555f5f55555f5f55555f5f55555f5fffff0000ffff0000ffff0000ffff0000f000f000f000f000f000f000f000f000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ffffffff000000000000000000000000
  | 0, 1 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a00000ffffffff0000ffff0000ffff0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffff0000aaaa0000aaaa0000aaaa0000f0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a0aaaaaaaa000000000000000000000000ff00ff00ff00ff00ff00ff00ff00ff00
  | 0, 2 => 0xffff0000000000000000000000000000fff0fff0000000000000000000000000aaaaaaaa555555555555555555555555ff0000ffff0000ffff0000ffff0000ffffccffcc8888888888888888888888880f0ff0f00f0ff0f00f0ff0f00f0ff0f0ffccffcc000000000000000000000000fafa0000fafa0000aaaa0000aaaa0000
  | 0, 3 => 0xff00ff00aa00aa00aa00aa00aa00aa00fafa0000fafa0000fafa0000fafa0000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8ff000000ff000000ff000000ff000000ffffff00000000000000000000000000f0c0f0c0c0c0c0c0c0c0c0c0c0c0c0c0aa88aa88888888888888888888888888ff00ff00aa000000aa000000aa000000
  | 0, 4 => 0x55555555555555555555555555555555ff00f000ff00f000ff00f000ff00f000ffffaaaa000000000000000000000000ffc0ffc0ccc0ccc0ccc0ccc0ccc0ccc0000000ffffffffffffffffffffffffff5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5faaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0ffffa0a0000000000000000000000000
  | 0, 5 => 0xffccffccccccccccccccccccccccccccfafa0000aaaa0000aaaa0000aaaa0000aaaa5555aaaa5555aaaa5555aaaa5555aaaa0000aaaa0000aaaa0000aaaa00000f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5fff00ff00cc00cc00cc00cc00cc00cc00fff0ff00000000000000000000000000ff00ff00ff000000ff000000ff000000
  | 0, 6 => 0x33333333333333333333333333333333f0f0a0a0f0f0a0a0a0a0a0a0a0a0a0a0fafafafa000000000000000000000000ff00aa00ff00aa00ff00aa00ff00aa00f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0cccc8888cccc8888cccc8888cccc88880000fffffffffffffffffffffffffffffff00000fff00000fff00000fff00000
  | 0, 7 => 0xff00ff00ffffff00ffffff00fffffff0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ff00f000ff000000ff000000ff0000000ff00ff00ff00ff00ff00ff00ff00ff0ffff0000ff000000ff000000ff000000ff00ff00000000000000000000000000ff00a000ff00a000ff00a000ff00a000cccc8080cccc8080cccc8080cccc8080
  | 0, 8 => 0x55aa55aa55aa55aa55aa55aa55aa55aafa00fa00fa00fa00fa00fa00fa00fa00ccccc0c0ccccc0c0ccccc0c0ccccc0c0fffff0f00000000000000000000000005555ffff5555ffff5555ffff5555ffff0000ffff00ffffff00ffffff00ffffffaaaaaaaa888888888888888888888888cccccccc888888888888888888888888
  | 0, 9 => 0xf0fffff0f0fffff0f0fffff0f0ffffff00ff00ff00ff00ff00ff00ff00ff00ff0f0a0a0a0a0a0a0a0a0a0a0a0a0a0a0ffcc0000cccc0000cccc0000cccc0000ffff0000aa000000aa000000aa00000000ff00ffff00ff00ff00ff00ff00ff00aa55aa55aa55aa55aa55aa55aa55aa55a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5
  | 0, 10 => 0xf0f0f0ff0f0f0f0f0f0f0f0f0f0f0f0faf00000faf00000faf00000faf00000ff00aa00ff000000ff000000ff000000aaa0a0a0aaa0a0a0aaa0a0a0aaa0a0a0ffff00000000ffff0000ffff0000fffff0f0f0f00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffafaa0a0fafaa0a0fafaa0a0fafaa0a0
  | 0, 11 => 0x505ffff0505ffff0505ffff0505ffff5555aaaa5555aaaa5555aaaa5555aaaa00ff00ff00ff00ff00ff00ff00ff00ff00ffffff00ffffff00ffffff00fffffff0f00f0ff0f00f0ff0f00f0ff0f00f0fff00ff0000ff00ff00ff00ff00ff00fffffff00000000000000000000000000000000000ffffffffffffffffffffffff
  | 0, 12 => 0xffffffffffffffff0000000000000000ffffaaaaffffaaaaffffaaaaffffaaaa00ffff0000ffff0000ffff0000ffff0000ff00ffffffffffffffffffffffffff55555555aaaaaaaaaaaaaaaaaaaaaaaaffffaa00000000000000000000000000fff00000ff000000ff000000ff0000005a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a
  | 0, 13 => 0xffff000000000000ffff000000000000ff00ff00ff000000ff00ff00ff000000ffffffffffff00000000000000000000ddccddccddccddccddccddccddccddccffffffff00000000ffffffff00000000fffff0f0fffff0f00000000000000000ffff0000ff000000ffff0000ff000000ff00ff0000000000ff00ff0000000000
  | 0, 14 => 0xf0f0f0f0f0f0c0c0f0f0c0c0f0f0c0c033333333222222223333333322222222aaaaaaaaffffffffffffffffffffffff00000000aaaaaaaaaaaaaaaaaaaaaaaaffff0000ffff00000000000000000000ff00ff00aa000000ff00ff00aa000000cfcfcfcfccccccccccccccccccccccccff00ff00ff00ff00ff000000ff000000
  | 0, 15 => 0xff00ff00ff00ff00ff00ff00aa00aa00fffff0f0fffff0f0fffff0f0fffff0f0fafafafaaaaaaaaafafafafaaaaaaaaaf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0ffffff00ffffff00ffff0000ffff0000c0c0c0c0ccccccccccccccccccccccccffff0000cccc0000cccc0000cccc000000ff00ff00ff00ff00cc00cc00cc00cc
  | 1, 0 => 0xfffff0f0fffff0f0fffff0f000ff00ff00ff000000ff00ff00ff0000ffffffff000000000000555500000000c8c0c8c0c8c0c8c0c8c0c8c0c8c0c8c0cccc8888888888888888888888888888ff00ff00ff00ff000000000000000000cccc888888888888cccc888888888888fa00fa00fa00fa00aa00aa00aa00aa00
  | 1, 1 => 0xffff00000f0f00000f0f00000f0f000088cc88cc88cc88cc88cc88cc88cc88cc555550505555505055555050555550500000ffff0000ffff0000ffff0000ffff000000000000ffff0000ffff0000fffff0f0f0f0f0c0f0c0f0c0f0c0f0c0f0c0ff00ff00ff00ff00ff00ff00ff000000ffff0000ffff00000f0f00000f0f0000
  | 1, 2 => 0xfafafafafafafafafafafafafafafafaffaaffaaaaaaaaaaffaaffaaaaaaaaaaff00ff00ff00cc00ff00ff00ff00cc00f0f0f0f0000000000000000000000000ffaaffaaffaaffaaffaaffaaffaaffaaaa00aa00aa00aa00aa00aa00aa00aa00000000ffffffffff000000ffffffffffffffffff00aa00aa0000000000000000
  | 1, 3 => 0xffff0000fff00000fff00000fff00000ffffaaaaffffaaaa0000000000000000f0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c00000ffff0000ffff00ffffff00ffffff555f555f555f555f555f555f555f555ff0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0fff0fff000000000fff0fff000000000ffff0000ffff5555ffff0000ffff5555
  | 1, 4 => 0xffccffccffccffccffccffccff00ff00ff00ff00fa00fa00fa00fa00ffccffccffccffcc0000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f00ff00ff00ff00ffffffffffffffffffffff0000ffff0000ff000000ff00000000000000ffffffff00000000ffffffffffffa0a0ffffa0a0ffffa0a0ffffa0a0
  | 1, 5 => 0xaaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a0fff0f0f0fff0f0f0fff0f0f0fff0f0f0555555555555555577777777777777770f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5faaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0ffff0000aaaa0000ffff0000aaaa0000ffffa0a0ffff0000ffffa0a0ffff0000000fffff000fffff000fffff000fffff
  | 1, 6 => 0xffffffffaaaaaaaaaaaaaaaaaaaaaaaa0000000000000000ffffffffffffffffff00f000ff000000ff00f000ff0000000000ffff0000ffff0000cccc0000cccc333033303330333033303330333033300f0f0f0f0a0a0a0a0a0a0a0a0a0a0a0aff00ff0000ff00ffff00ff0000ff00ffffff0000ffff0000fafa0000fafa0000
  | 1, 7 => 0xfff0f0f0000000000000000000000000cccccccccccccccc8888888888888888ff00ff000f000f00ff00ff000f000f00ffff0000ffff5555ffff5555ffff5555fff00000ff000000fff00000ff000000f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0ff00ff00aa00aa00ff00ff00aa00aa00f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0
  | 1, 8 => 0xf0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5ff00ff00ff33ff33ff00ff00ff33ff33ffffffff0000000000000f0f00000000cccfcccfcccfcccfcccfcccfcccfcccfaaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a8ff00ff00ff00ff00aa00aa00aa00aa000055005500550055005500550055005500ff55ff00ff55ff00ff55ff00ff55ff
  | 1, 9 => 0xfffffffff0f0f0f0f0f0f0f0f0f0f0f0aaffaaffaaffaaffaaffaaffaaffaaff00aa00aa00aa00aa00aa00aa00aa00aaffffffffff00ff00ff00ff00ff00ff00fff0fff0fff0fff0fff0fff0fff0fff00f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0000ffff5555ffff0000ffff5555fffff0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c0
  | 1, 10 => 0xf0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0faf0f0f0faf0f0f0faf0f0f0faf0f0f0f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0ffffff00ff00ff00ffffff00ff00ff00fafafafafafafafa0000000000000000aaaaaaaaaaaaaaaa8888888888888888ffffa0a0ffff0000ffff0000ffff0000aa88aa88aa88aa88aa88aa88aa88aa88
  | 1, 11 => 0xffff0000eeee0000eeee0000eeee0000aaaaaaaaaa88aa88aa88aa88aa88aa88fffcfffc000000000000000000000000aaaaaaaaaaaaaaaa0000000000000000ffffffff000055550000555500005555ffffffffccccccccccccccccccccccccf0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0ffcc0000ffcc0000ffcc0000ffcc0000
  | 1, 12 => 0xff05ff05ff05ff05ff05ff05ff05ff05eecceecccccccccccccccccccccccccc00ff00ff00ff00ff33ff33ff33ff33ffffffa0a000000000ffffa0a000000000ffffff00ffffff000000000000000000ffffffaa000000000000000000000000ff00ff00cc00cc00ff00ff00cc00cc00ffffffffaaaaaaaa0000000000000000
  | 1, 13 => 0xffffffff003300330033003300330033cccccccccccc8888cccccccccccc8888fafafafaf0f0f0f0f0f0f0f0f0f0f0f0ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ffffaaaaaaaaaaaaffffaaaaaaaaaaaaffccffccffccffccffccffccffccffccaaaaaaaaaaaa8888aaaaaaaaaaaa8888
  | 1, 14 => 0xffffa0a0ffffa0a00000000000000000ffff0000ffff3333ffff3333ffff3333ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8ffff0000ffff0000fffff0f0fffff0f0ffff0000fffff0f0fffff0f0fffff0f0ffffffffaa00aa00aa00aa00aa00aa00ffffffff00000000cccccccc000000000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a
  | 1, 15 => 0xf0f0f0ff0f0f0f00f0f0f0ff0f0f0f055505550555055505550555055505550ffff0000ffff00000000ffff0000ffffff00ff00fc00fc00fc00fc00fc00fc000033ffff0033ffff0033ffff0033fffffafafafa00000000fafafafa00000000ffffffff000f000f000f000f000f000ffcccfccccccccccccccccccccccccccc
  | 2, 0 => 0xc8c8c8c8c8c8c8c88888888888888888fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccc0c0ccccc0c0ccccc0c00f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3fff00ff000f000f000f000f000f000f00ffffff0000000000ffffff0000000000f0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f50000ffff0000aaaa0000aaaa0000aaaa
  | 2, 1 => 0xff00ff00ff00ff00aa00aa00aa00aaffff0000ffff0000aaaa0000aaaa0000cccccccc88888888cccccccc88888888ffffffff00000000aaaaaaaa0000000000000000ffffff00ffffff00ffffff00ffff0000ffff0000cccc0000cccc0000ffccffcc00000000ffccffcc0000000000000000fff0fff0fff0fff0fff0fff0
  | 2, 2 => 0xff00ff00ff00ff00ffffff00ffffffffcc0000cccc0000ffcc0000cccc0000f0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0ffffffff000000ff0000000000000000ffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbbbbbbbbb0000000000ff00ff00ff00ff00ff00ff
  | 2, 3 => 0xfffffafa000000000000000000000000ffffff00ffffff00ffffff00ffffff00ffff0000ffff0000aa000000aa000000ff00ff0fff00ff0fff00ff0fff00ff0fff00aa00ff00aa00aa00aa00aa00aa00ff00ff00ff55ff55ff55ff55ff55ff55aaaaaaaa00000000aaaaaaaa00000000ff00ff00ff00ff00cc00cc00cc00cc00
  | 2, 4 => 0xfa00fa00aa00aa00aa00aa00aa00aa00ffff0000ffff00ffffff0000ffff00ffffff0000cccc0000ffff0000cccc000055555555444444444444444444444444ff55ff5500000000000000000000000000ff0fff00ff0fff00ff0fff00ff0fffffff0505ffff0505ffff0505ffff0505ffff0000ffff00ffffff00ffffff00ff
  | 2, 5 => 0xf0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0aaaaaaaaaa88aa88aaaaaaaaaa88aa88ccccccccddddddddddddddddddddddddf0f0f0f0f5f5f5f5f5f5f5f5f5f5f5f500ff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0faaaaaaaa88888888aaaaaaaa88888888
  | 2, 6 => 0x5050505050505050505050505050505ff00f000ff00f000ff000000ff000000fafaf0f000000000000000000000000000ff00ff00ff00ff55ff55ff55ff55fff0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0ffffffffa0a0a0a0a0a0a0a0a0a0a0a0ffff0000fcfc0000fcfc0000fcfc0000cccccccccccc8888cccc8888cccc8888
  | 2, 7 => 0xf0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ffff0000ffaa0000ffaa0000ffaa0000fafaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000ffff0000ff000000ffff0000ff005f5f00005f5f00005f5f00005f5f0000aaaaaaaaaaaa0000aaaa0000aaaa0000ffffffffffff0000ffff0000ffff0000
  | 2, 8 => 0xfe00fe00fe00fe00fe00fe00fe00fe00ffff5555ffff5555ffff5555ffff555555550000555500005555000055550000ffffffcc000000000000000000000000ffff0000ffff0000fff00000fff00000ccccccccddddddddccccccccdddddddd5555555577777777777777777777777733333030333330303333303033333030
  | 2, 9 => 0xf0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0aaaaaaaa55555555aaaaaaaa55555555ffffffffaaaa0000aaaa0000aaaa0000ccccccc0ccccccc0ccccccc0ccccccc00f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3fff00ff00fa00fa00fa00fa00fa00fa0000000000ffffffffffffffff00000000ccccccccccccccccccc0ccc0ccc0ccc0
  | 2, 10 => 0xc8c8c8c888888888888888888888888800ff00ff00cc00cc00cc00cc00cc00cc0000ffff0000cccc0000cccc0000ccccaaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa00f0f0f0ffffffffffffffffffffffffffff0ff00fff0ff00fff0ff00fff0ff0000005555000055550000555500005555f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
  | 2, 11 => 0xccccccccccccccccc8c8c8c8c8c8c8c805ff05ff05ff05ff05ff05ff05ff05ff00ff00f000ff00f000ff00f000ff00f0ff00fa00ff00fa00ff00fa00ff00fa00ff00ff00ff00ffffff00ffffff00ffff00005f5f00005f5f00005f5f00005f5fff00aa00ff000000ff00aa00ff00000000005555ffffffffffffffffffffffff
  | 2, 12 => 0xffffffffff000000ff000000ff000000ff00ff00fff0fff0fff0fff0fff0fff0cccccccccc88cc88cc88cc88cc88cc88ffff0000ffaa0000ffff0000ffaa0000ffff0000fafa0000fafa0000fafa0000ff00ff00ff00ffffff00ff00ff00ffffffffffff000000000505050500000000fafaaaaa000000000000000000000000
  | 2, 13 => 0xcccccfcfcccccfcfcccccfcfcccccfcfffffaa00ffffaa00ffffaa00ffffaa00aaaaaa88aaaaaa88aaaaaa88aaaaaa88ffffff0000000000ff00ff00000000000000ffffffff00000000ffffffff0000f0c0f0c0c0c0c0c0f0c0f0c0c0c0c0c0ccccccccccccc0c0ccccccccccccc0c0ffffffff000f000f0000000000000000
  | 2, 14 => 0xfa00aa00fa00aa00fa00aa00fa00aa00fffffff000000000000000000000000055555555fffffffffffffffffffffffff0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3fafafafaaaaaaaaaaaaaaaaaaaaaaaaaffff0000ffff0000ffff0000aaaa0000ffffffff0000ffff0000ffff0000ffff0000ffff000000000000000000000000
  | 2, 15 => 0x5050505ffffffffffffffffffffffffcccccccccccccccccc88cc88cc88cc88ff00ff00ff00ff00ff55ff55ff55ff5500ff00ff00ff000000ff000000ff00000000fafa0000fafa0000fafa0000fafaff00ff00ff00f000ff00ff00ff00f000ff00ff00ff00aa00ff00aa00ff00aa00ffff0000ffff0000fcfc0000fcfc0000
  | 3, 0 => 0xff00ff00ff33ff33ff33ff33ff33ff33ffffaa00ffffaa000000000000000000ff00ff00fc00fc00ff00ff00fc00fc00ffffffff00aa00aa00aa00aa00aa00aa0000ffff0000ffff3333ffff3333ffff00000f0fffffffffffffffffffffffffffee0000ffee0000ffee0000ffee0000cccccccccccccccccccccccc88888888
  | 3, 1 => 0xffffaaaaffffaaaaffffaaaaff00ff00ff00cc00ff00cc00ff00cc000000ffff0000ffff0000aaaa0000aaaaaaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffff0000ffff0000ffff0000cccc0000fffffcfc000000000000000000000000aaaaafafaaaaafafaaaaafafaaaaafaffffc0000fffc0000fffc0000fffc0000
  | 3, 2 => 0xfffff0f000000000fffff0f000000000ff00ff00ff00ff00ee00ee00ee00ee00fff0fff0ff00ff00ff00ff00ff00ff00fafaf0f0fafaf0f0fafaf0f0fafaf0f0f0f0f0f0f0a0f0a0f0a0f0a0f0a0f0a0fffafffa000000000000000000000000ffffff00ffff0000ffff0000ffff0000fff0ff00fff0ff000000000000000000
  | 3, 3 => 0x55775577557755775577557755775577ff00aa00ff00aa00ff000000ff000000aa88aa8888888888aa88aa8888888888ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0cdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd0fff0fff0fff0fff0fff0fff0fff0fffffccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaa88888888
  | 3, 4 => 0xff00ff00aa00aa00aa00aa00aa00aaff55ff55ff55ff55ff55ff55ff55ff5555005500550055005500550055005500f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ffffffff55555555555555555555555555555555000000000000000000000000ff00ff00ffffffffffffffffffffffff00000000ff00ff00ff00ff00ff00ff00
  | 3, 5 => 0xff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00f0f0f0f0f3f3f3f3f3f3f3f3f3f3f3f3f0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3ff00aa00aa00aa00aa00aa00aa00aa00ffff0000eeee0000ffff0000eeee0000ccccccccccc0ccc0ccc0ccc0ccc0ccc055555555555555554444444444444444
  | 3, 6 => 0xfa00fa00fa00fa00fa00fa00fa00fa00ff00aa00ff00aa00ff00aa00ff00aaff00ff00ff00ff00ff00aa00ff00aa00fffff000fffff000fffff000fffff000ff550000ff550000ff550000ff550000ffff0000ffff0000ffff0000ff000000ff00ff55ff00ff55ff00ff55ff00ff5500000000fafafafafafafafafafafafa
  | 3, 7 => 0xfaf0faf0faf0faf0faf0faf0faf0faf0ffff00aaffff00aaffff00aaffff00aa00000f0f00000f0f00000f0f00000f0ffff0fff0f0f0f0f0f0f0f0f0f0f0f0f0ffffffff00ff00ff00ff00ff00ff00ff00ff00ff000000000000000000000000f0f0f0f0f0f0a0a0f0f0a0a0f0f0a0a055555555aaaaaaaa55555555aaaaaaaa
  | 3, 8 => 0xffff0000ff000000ff000000ff00ff00ee00ff00ee00ff00ee00ff00ee000000ffff5555ffff5555ffff5555ffff333322223333222233332222333322220000fff00000fff00000fff00000fff000330033333333333333333333333333ffaaaaaaffaaaaaaffaaaaaaffaaaaaafafa0000aaaa0000fafa0000aaaa0000
  | 3, 9 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0accccc8c8ccccc8c8ccccc8c8ccccc8c8ccccccccc8c8c8c8c8c8c8c8c8c8c8c8ffffff00ffff00000000000000000000ffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000000000000cc00ccccccccccccccccccccccccccffff0000ffff3333ffff0000ffff3333
  | 3, 10 => 0xf0f0f000f0f0f000f0f0f000f0f0f000aaafaaafaaafaaafaaafaaafaaafaaafaaaaaaaaaaa0aaa0aaa0aaa0aaa0aaa0fa00f000fa00f000fa00f000fa00f0000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cffffffff00000f0f00000f0f00000f0faaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8afafafafafafafafafafafafafafafaf
  | 3, 11 => 0xfffff0f0ffff0000ffff0000ffff0000ffffffff000000000033003300000000ffaaffaaaaaaaaaaaaaaaaaaaaaaaaaaff00fc00ff00fc00ff00fc00ff00fc00f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0ffffffff050505050505050505050505ffffaaaaffff0000ffff0000ffff0000
  | 3, 12 => 0xaaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8fffa0000fffa0000fffa0000fffa0000f0f0f0f0ffffffffffffffffffffffff00000000f0f0f0f0f0f0f0f0f0f0f0f0fafaaaaafafaaaaafafaaaaafafaaaaaffffffff00000000ff00ff000000000000ff00ff55ff55ff55ff55ff55ff55fffaaafaaafaaafaaafaaafaaafaaafaaa
  | 3, 13 => 0xaaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa00f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0cffff0000aa000000ffff0000aa0000000000ffffffffffff0000fffffffffffff0f0f0f0e0e0e0e0e0e0e0e0e0e0e0e000000000555555555555555555555555aaaaaaaaa8a8a8a8a8a8a8a8a8a8a8a8c8c8c0c0c8c8c0c0c8c8c0c0c8c8c0c0
  | 3, 14 => 0xfffff000fffff0000000000000000000a0a0ffffa0a0ffffa0a0ffffa0a0ffff32323232323232323232323232323232cccccc88cccccc88cccccc88cccccc8833333333222222222222222222222222ffeeffee000000000000000000000000ff00ff00ff00ff00ff00ff00cc00cc000f0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c
  | 3, 15 => 0xff00ff33ff33ff33ff33ff33ff33ffffff000fffff000fffff000fffff000f55ff55ff55ff55ff55ff55ff55ff55ffffff0000ffffffffffffffffffffffff00000000ffff0000ffff0000ffff0000ffff0f0fffff0f0fffff0f0fffff0f0f0f0f00000f0f00000f0f00000f0f0000ffff0033ffff0033ffff0033ffff0033
  | 4, 0 => 0xffffa000ffffa000ffffa000ffffa000fefefefe000000000000000000000000ccc0c0c0ccc0c0c0ccc0c0c0ccc0c0c055445544554455445544554455445544ccccddddccccddddccccddddccccdddd000000ff000000ff000000ff000000ff00330033ffffffffffffffffffffffffaaaaaaaaaaaaa0a0aaaaa0a0aaaaa0a0
  | 4, 1 => 0xffffeeee000000000000000000000000ffffff00ff00ff00ff00ff00ff00ff000000ffff3333ffff3333ffff3333ffffaaaaffffaaaaffffaaaaffffaaaaffff0000aaaa0000aaaa0000aaaa0000aaaa00ff00ff00ffffff00ff00ff00ffffffff00ff00fff0fff0ff00ff00fff0fff0ffffffff0000000000000000ffffffff
  | 4, 2 => 0xffff0000ffcc0000ffcc0000ffcc0000ff00ff00ee00ee00ee00ee00ee00ee000f0f0f0f5f5f5f5f5f5f5f5f5f5f5f5f0000ffcc0000ffcc0000ffcc0000ffcc000f000f000f000f000f000f000f000ffefe0000fefe0000fefe0000fefe0000aaaaaaaaaaaa8888aaaa8888aaaa88880f0f0f0f3f3f3f3f3f3f3f3f3f3f3f3f
  | 4, 3 => 0xf5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f550505050505050505050505050505050ffff0000ffff0000ffcc0000ffcc0000c8c88888c8c88888c8c88888c8c88888ff00ff00ff00f000ff00f000ff00f000ff0fff0fff0fff0fff0fff0fff0fff0f0f000f000f000f000f000f000f000f00ffffffff000000ff000000ff000000ff
  | 4, 4 => 0xffffffffffffffffff00ff00ff00ff00ffff0000ffff0000ffff5555ffff5555fffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000fcfcfcfcfcfcfcfc0000000000000000aabbaabbaabbaabbaabbaabbaabbaabbfaf0faf0000000000000000000000000000f000fffffffffffffffffffffffff
  | 4, 5 => 0xf0f0f0f0f0f0f0f5f5f5f5f5f5f5f5fffffffff00000000f0f0f0f000000000ffffffffffffffffccccccccccccccccfffffffffcfcfcfcfffffffffcfcfcfc0000000055555555ffffffffffffffffeeeeeeeeccccccccccccccccccccccccffffffffccccccccffffffffccccccccf0f0f0f000000000f0f0f0f000000000
  | 4, 6 => 0xfffffffff0f0f0f00000000000000000f0f0f0f0fffffffff0f0f0f0ffffffff33333333333333332222222222222222ffffaaaa00000000ffffaaaa00000000aaaa0000aaaa00000000000000000000ffffffaaffffffaa0000000000000000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcaa000000aa000000aa000000aa000000
  | 4, 7 => 0xffffffff00330033ffffffff00330033fffffffffffffffff000f000f000f000ffffffffffffffffaaaaaaaaaaaaaaaafff0f0f000000000fff0f0f000000000ffffffff555555550000000000000000ffaaff00ffaaff00ffaaff00ffaaff00ffffffff00000000ffffffff0000ffff000000000000ffffffffffffffffffff
  | 4, 8 => 0xffff0000cccc0000ffff0000cccc00000000ffffffff0000000000000000fff0fff0ff00ff00fff0fff0ff00ff00ffffffffff00ff00ffffffffff00ff00ffccffccccccccccffccffccccccccccffffffffffffffff00000000fffffffffff00000fff00000ff000000ff000000fafaaaaafafaaaaa0000000000000000
  | 4, 9 => 0xfc00fc00fc00fc00fc00fc00fc00fc0005050505ffffffff05050505ffffffff0f0f0f0f0f0f0f0fffffffffffffffffffffffff00000000ffffffffffffffffffffffffffffffffa0a0a0a0a0a0a0a000000000ffccffcc00000000ffccffcc55555555555555550000000000000000fffffffff000f0000000000000000000
  | 4, 10 => 0x33003300330033ffffffffffffffffffff0000ffffffffffff0000fffffffff0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0ffffffffaaaaaaaaffffffffaaaaaaaafffff0f0f0f0f0f0fffff0f0f0f0f0f0ffaaffaaff00ff00ff00ff00ff00ff00fffffffffcfcfcfcfcfcfcfcfcfcfcfcfffffffff0f0f0f0fffffffff0f0f0f0
  | 4, 11 => 0xffffffff00000000a0a0a0a000000000fefefefe00000000fefefefe00000000ffffaaaaaaaaaaaa00000000000000005555555555555555ffffffffffffffffffffffff00ff00ffffffffff00ff00fffffafffafffafffafffafffafffafffaffffffff00000000ffffffffffff0000ffffffffffffffffffffffff00000000
  | 4, 12 => 0xeeeeeeeeeeeeeeeeccccccccccccccccfffffffffffff0f00000000000000000ffffffff00000000ffffffff555555550000ffff0000ffff0000000000000000aaaaaaaaaaaaaaaaaaaa0000aaaa0000fffff0f0ffff0000fffff0f0ffff0000fff0fff0fff0fff00000000000000000ffffffcc00000000ffffffcc00000000
  | 4, 13 => 0xfffffffffffff0f0fffffffffffff0f00000000000000000fffffffff0f0f0f0ffaaffaa00000000ffaaffaa00000000aaaaaaaaaa00aa00aaaaaaaaaa00aa00ffffffffffffffffffff0000ffff0000f0f00000f0f000000000000000000000ffffffffaaaa00000000000000000000ffffffff0000ffff0000000000000000
  | 4, 14 => 0xffffffffffffffffffffff00ffffff00aaaaaaaaaaaa0000aaaaaaaaaaaa0000ff00ff00ff00ff00ff00cc00ff00cc00ffffffff00000000ffffff0000000000fffffffff0f0f0f0ffffffff00000000555555550000000055555555000000000000ffff00ffffff0000ffff00ffffffffff0000fafa0000ffff0000fafa0000
  | 4, 15 => 0xf0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0ff00cc00ff00cc00ff00cc00ff00cc00ffffffffffffffffaaaa0000aaaa000000000000ffffffff00000000cccccccc000f000fffffffff000f000fffffffff00000000ff00ff0000000000ff00ff00ffffffffffff0000ffffffffffff0000
  | 5, 0 => 0xffffaaaaffff00000000000000000000ffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffccccccccf0f0f0f0f0f00000f0f00000f0f00000ffffffff00000000ffff000000000000fffff0f0fffff0f0ffff0000ffff0000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffff0000ffffffffffff0000ffff
  | 5, 1 => 0xff000000ffffffffffffffffffaaaaaaaaaaaaaaaaffffffffffffffff0000000000000000aaaaaaaaaaaaaaaaccffccffccffccffccffccffccffccffffffffffffffffff0f0f0f0f0f0f0f0faaaa0000000000000000000000000000ffffffffcccccccc0000000000000000ffffffffffffffffff000000ff000000
  | 5, 2 => 0xff00ff00ff00fffffffffffafafafa0000000000000000fafaf0f000000000fafaf0f00000000000003333000033330000333300003333ccccccccffffffffccccccccffffffffff55ff55ff55ff55000000000000000000000000333333333333333333333333a000a000a000a000a000a000a000a000
  | 5, 3 => 0xeeeeeeee00000000eeeeeeee0000000000ff00ff0000000000ff00ff00000000fffffffff0f00000f0f00000f0f00000f0f0f0f0f0f0f0f0f000f000f000f000eecceecceecceecceecceecceecceeccffffffffffffffffaa00aa00aa00aa00f0f0f0f0f0f0f0f0f0f00000f0f00000ffffffff00000000ffffffffaaaaaaaa
  | 5, 4 => 0xffffffff00aa00aaffffffff00aa00aaeeeecccceeeecccceeeecccceeeeccccfffcfffcfffcfffcfffcfffcfffcfffcff00ff00ff00ff00fff0fff0fff0fff0ffffcccccccccccccccccccccccccccc0000ffff000000000000ffff00000000fcccfcccfcccfcccfcccfcccfcccfccce0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
  | 5, 5 => 0xfffffafa00000000fffffafa00000000ffffffccffffffccffffffccffffffccfffffcfc00000000fffffcfc00000000ff55ff5500000000ff55ff550000000000000000000000000000ffff0000ffffffffffffff00ff000000000000000000ffffffffeeeeeeeeffffffffeeeeeeeefffff0f000000000ffff000000000000
  | 5, 6 => 0xfff0fff0ff00ff000000000000000000ffffaaaaffff0000ffffaaaaffff0000ffffffffffffffff5555555555555555000000000f0f0f0f000000000f0f0f0f00000000ffffffff00000000ffff0000ffffffffaa00aa00000000000000000000000000000000005555555555555555fafafafaf0f0f0f0fafafafaf0f0f0f0
  | 5, 7 => 0xaaaaaaaaffffffffaaaaaaaaffffffff0f0f0f0f000000000f0f0f0f00000000ffffffff0f0f0f0fffffffff0f0f0f0fffffffffffaaffaa0000000000000000ffaaffaaffaaffaaaaaaaaaaaaaaaaaaffffccccffffccccffffccccffffccccaa00aa0000000000aa00aa000000000000000000ffff000000000000ffff0000
  | 5, 8 => 0xffffffffffffffff00ff00ff00ff00fff0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ffffffffffffffff00000000aaaaaaaaffffffffff000000ffffffffff000000ffffffff0000000000ff00ff00000000ffffffffffffffff000f000f000f000ff000f000000000000000000000000000fffffff000000000fffffff000000000
  | 5, 9 => 0xffffffffffffffffffffaaaaffffaaaaffffffffffff0000ffffffff00000000ffaaffaa000000000000000000000000ffffccccffffccccccccccccccccccccfcfc0000fcfc0000fcfc0000fcfc000000ff00ffffffffff00ff00fffffffffffff0fff0fff0fff0f0f0f0f0f0f0f0f00000000000ff00ffffffffffffffffff
  | 5, 10 => 0xffffffff00000000aaaaaaaaffffcccc000000000000000000000000ffffffffffffffff00aa00aa00aa00aa55555555777777775555555577777777ffccccccffccccccffccccccffccccccffffffaaffffffaaffffffaaffffffaaff000000ff000000000000000000000000000000333333330000000033333333
  | 5, 11 => 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8ffffffffeeeeeeee0000000000000000ff000000000000000000000000000000ffaa0000ffaa0000ffaa0000ffaa0000ff00ff00ff00ff00ff00ff0000000000ffffffffffffffff00000000ff00ff000000000000000000ffffaaaaffffaaaaffeeffee00000000ffeeffee00000000
  | 5, 12 => 0xffffffff00000000ffccffcc00000000ffffffffffffaaaaffffaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0fafafafafafafafaf0f0f0f0f0f0f0f0ffffffff000000000f0f0f0f00000000a0a0a0a0a0a0a0a00000000000000000ffffeeeeffffeeee0000000000000000aaaaaa00aaaaaa00aaaaaa00aaaaaa00
  | 5, 13 => 0xffffff00ffff0000ffffff00ffff0000ffffffffffffffff00000000ffff0000ffeeffeeffeeffeeffeeffeeffeeffeeffffccccffffcccc0000000000000000ffffffff00000000ffffffffff00ff00fff0fff0f0f0f0f0fff0fff0f0f0f0f0ffffffff00000000fffffffff0f0f0f0ffffffffa0a0a0a0ffffffffa0a0a0a0
  | 5, 14 => 0xfffffffffff0fff0fffffffffff0fff0f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0f000f00000000000f000f00000000000fff0fff0fff0fff0ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f000000000fffff0f0f0f0f0f00000000000000000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ffffffffffccffccffccffccffccffcc
  | 5, 15 => 0xfaf0faf0faf0faf00000000000000000fffafffa00000000fffafffa00000000ffffffffffccffccffffffffffccffccffff0000ffff0000f0f00000f0f00000000000000000000000000000ffffffffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfff00ff00ff00ff000f000f000f000f0000000000fff0fff000000000fff0fff0
  | 6, 0 => 0xffffffffffaaffaaffaaffaaffaaffaaffffffff00000000ffffaaaa00000000ddddddddddddddddddddddddddddddddff00ff00ff00ff00ffffffffffffffff0000555500005555ffffffffffffffffffffffffaa00aa00ffffffffaa00aa00fffffffffffffffffafafafafafafafaeeee0000eeee0000eeee0000eeee0000
  | 6, 1 => 0xfffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ffffffffffffffff0505050505050505ff00ff00f000f000f000f000f000f000ffffffffffffff00ffffff00ffffff000000ffff0000ffff5555ffff5555fffffefefefefefefefefefefefefefefefeffffffffffffffff0000000000ff00ff
  | 6, 2 => 0xfa00fa00aa00aa00fa00fa00aa00aa00fafafafaf0f0f0f00000000000000000ffffffff000000ffffffffff000000ffff00ff00ff00ff00ff33ff33ff33ff33ccccffffccccffffccccffffccccffffffffffffffffffffff00ff0000000000ffffffffffffccccffffccccffffccccfafafafafafafafaaaaaaaaaaaaaaaaa
  | 6, 3 => 0xfcfcfcfcccccccccfcfcfcfcccccccccffffff00ffffff00ff00ff00ff00ff00ffff0000f0f00000f0f00000f0f0000003030303030303030303030303030303eeeeeeee00000000000000000000000000000000ffffffff0f0f0f0fffffffffaa00aa0000000000000000000000000000ff00ff00cc00cc00ff00ff00cc00cc
  | 6, 4 => 0xffffffffffffffff0000000033333333ffffa0a0ffffa0a0ffff0000ffff0000f0f00000000000000000000000000000a0a00000a0a00000a0a00000a0a00000f0f0f0f0f000f000f000f000f000f000fffffffff000f000f000f000f000f000ee00ee00ee00ee00ee00ee00ee00ee00ffffffffffffccccffffffffffffcccc
  | 6, 5 => 0xfffffffffff0fff0000000000000000000330033003300330033003300330033fcfcccccfcfcccccfcfcccccfcfcccccfffffcfcfffffcfcfffffcfcfffffcfc0f0f0f0f0f0f0f0f0000000000000000f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5ffffffffffffffff000000000f0f0f0faaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0
  | 6, 6 => 0xff00ff33ff33ff00ff00ff33ff33ffffffffffffffffffffaaffaaffaaffaaaaaaaaaaaa00aa00aa00aa00aa00aa0000000000fafafafa00000000fafafafaccccccccffffffffffffffffffffffffffff0000ffff0000ffff00000000000000000000ffffffff00000000ff00ff00ffffffffaaaaaaaaffffffff00000000
  | 6, 7 => 0xffffffffaaaa0000ffffffffaaaa000000000000ffffff0000000000ffffff00aaaaaaaaaaaaaaaaaaaaaaaa00000000ffffffff00005555ffffffff00005555fffffffffffffffff0f00000f0f00000fafafafa00000000aaaaaaaa00000000f0000000f0000000f0000000f0000000fffcfffc00000000fffcfffc00000000
  | 6, 8 => 0xff00ff0000000000ff00ffffffffff00000000ffffcccc000000000000000000000000ff00ff00ff00ff00aaaa8888aaaa8888aaaa8888aaaa888800ff00ff00ff00ff0000000000000000fffffafafffffafafffffafafffffafaffffffffffffffffffffffffaaaaaaaafcfcfcfccccccccccccccccccccccccc
  | 6, 9 => 0xfffffff0fffffff0fffffff0fffffff0ffffffffffffffff00000f0f00000f0fffaaffaaffaaffaaff00ff00ff00ff00ffffffff00000000fcfcfcfc0000000000000000ffffffff33333333ffffffffffffffffffffffff00000000f0f0f0f055555555ffffffff55555555ffffffff00000f0fffffffff00000f0fffffffff
  | 6, 10 => 0xf0f0f0fffffffff0f0f0f0fffffffff11111111111111111111111111111111ffffffff00000000f0f0000000000000fffffffffff0fff0fff0fff0fff0fff0ff00ff00f000f000ff00ff00f000f000fff0fff0f0f0f0f000000000000000000000ffff0000ffffffffffffffffffff00ff00ff00ff00ff00ff000000ff0000
  | 6, 11 => 0xffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeeffccffcc00000000cccccccc00000000a0a0a0a0000000000000000000000000fffffffffafafafafafafafafafafafaececececececececececececececececfffffffffffff0f0fffff0f0fffff0f0ffffffffeeeeeeeeeeeeeeeeeeeeeeee
  | 6, 12 => 0xaaaaaaaa00000000aaaaaaaa0000000000000000ffffffff00000000ffaaffaaffaaffaa0000000000000000ffffffffffffffff0000ffff0000fffff0f0000000000000f0f0000000000000fcfcfcfc0000000000000000000000000000000000000000fffff0f0fffff0f0ffffffff00000000ff00000000000000
  | 6, 13 => 0xfffffffff000f000fffffffff000f000fcfcfcfc00000000fcfcfcfc00000000ff00ff00ffffffffff00ff00fffffffffffffffffffffffffcfcfcfcfcfcfcfcccccccccccccccccffffffffffffffffaaaaaaaaaaaaaaaaaa00aa00aa00aa000000000000000000ffff0000ffff0000ffff0000ffff0000ffffffffffffffff
  | 6, 14 => 0xfffffffffffffffff0f0f0f000000000fffffffffffffffffffff0f0fffff0f0eeeeeeeecccccccceeeeeeeeccccccccaaaa000000000000aaaa000000000000ffffffffffffff00ffffffffffffff00ffccffccffccffcccccccccccccccccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x100607c0a0254080781d03c0050700d0180c06d4040201a064005034060301805d40400c06004165010080340605541403406030005010080340c04d4080180c0480050100d018010454080181003c00503808034060314080180b028095020070180500140400c02004005
  | 5, 0, 1 => 0xd0330182c001408034320b02550c428034060314300342f030005020060b80f001408034060b4005020060b02b00140d0182a0300b50700d0180c0a54280340609c1750100803419045426034060302550100d0900c0014230700d0180c50201e0182200140803406084205
  | 5, 0, 2 => 0x20330184300140d0180c1083a50700d0bc0c05d4040200d104115010080284002543003406030115034060303f05d4040f82a0300050f40d0180c05d4040180c0f00050ec0d018270e943000c020300050e40d0e00c0014280340c0dc175020060b0360014080780603c355
  | 5, 0, 3 => 0x200d0bc0c02d40d0180c12c3a50200d0180b10540801c060840050104a0340603141c0340c0dc1b5020070182111140403406124005010080184800141c0340609c1b50200d018210954040340611c005078460180f0014040f8060040050ec0d030370e940801c45030445
  | 5, 0, 4 => 0x20330182c00140402006030525010060a80c0294080cc320b00050a0060305105d4081400603c005010080f8410014080182113c0050c03e0180c00143000c060040050104e0180c0014260cc06030005020060b04d0014040201d03c3550e4330180c0014080344c064005
  | 5, 0, 5 => 0x100d0180c16941c034060305951600801c060854080cc06084005010460180f0d5404020570180c5020560180f0014081301a0300051540d0180c05d43b0180c1443a5020070185400140803406030535020330182c095408034380302050201e0180f0014041181d03c005
  | 5, 0, 6 => 0x160080cc060b140402006180005010080bc0c0294080340b1000950ec0d0bc0c0e9404020060284150200603c5f00140803406178005010030080c05942601c450300050d00d0c82c00140701821174005034060305c06d41c0180c1441b5020070843700140816c06030005
  | 5, 0, 7 => 0x20071142100140d0180c1940051903b034060314040200d0186350700d0180c189461034060303a50102a0680c0014040341f1000950780603c5d0014330182c1740050201e03c370014080cc2c0dc0050a00d0180c05d43903406030205160080780603d42601c06084005
  | 5, 0, 8 => 0xec0d0180c0e94040342f004005
  | 6, 0, 0 => 0x34061e42a0300060100d0180c1e0006010081dc06030006010080340c1d80061d4040200d0187461ac70034060307361bc72034060306760100803471030006010700180c1440060201e0340609c0061bc6e034060306d6010080346c0300061ac0801c060846a601026034060300061a4680340c0dc676198080cc060b0006
  | 6, 0, 1 => 0x100803484030006010080340c20c0060ec0d0180c00082601008034810300060100d0180c2000061ac340cc060b06760107f034060300061f80801c0c0dc006010080300a0dc0061bc6e03406030006010081f40603c006160080ec0d0180c6010080180c028096010080187c09c0061ec1c03406030006160040200d1e80c6
  | 6, 0, 2 => 0x1008034062340061ac3903438030676010060301f1440061f8070180c1740061ac080182c0d8676010060300a1740061c00d0180c2300060200d0180c22c176010082280603000601089034060300060200d0180c22000621c040200d0180c60100d0180c218006010080f80609c00601008034060308560200d0180c108006
  | 6, 0, 3 => 0x109900c0203067626008034060300060203b0340c0dc006020970180f230006010960340624800616004020061f00c61ac3000c020306760109503406030006010080340610494601093034062480060700d0180c244676160080780d0180c60100d0180c1749060200d0180c23c0060100d0308e174006010080180c144166
  | 6, 0, 4 => 0x10080180c290946010080344503044628c6b2880d0180c602007018212846762800801c0603000627c08034060300061ac26034060309e60200d0180c230166010080340609c1b6160040203e0180c60200d01c060840060100827406030006034060301f2300060200d0180c270006010080340626c006010080189a09c006
  | 6, 0, 5 => 0x10080180c2b0006010080180c2ac9460200d0180c02c3a61ac040180c0f0676160040200d0182762a8080340609c006280080343803000601008018411440062a408034060300060200d0180c2a0006010a70200d0180c6010a6034060300060ec0d0180c1740061ac3003406030a56010080342f0309460c0080340609c006
  | 6, 0, 6 => 0x10080180c2c80060c00d00c060300060780d0180c1740060001c034060301b5010b103406030676020b0034060300060200d0184123000601008034062bc006010ae00c06030006010080bc0c14400616004020060309a61ac3b0340603082601008034062b4006010971180603c0060200d018790309460201e0340c0dc006
  | 6, 0, 7 => 0x1008034be09c006010bd0180c1440062f00803406030006160aa0200d0180c6010b9034060300062ec0803406030006010082e806030006010b92e006030006020061e40c14400601008034062dc4162d8691a00d0180c6010b503406030006160300200d0180c6010061f00c1740060200d0180c2d0006010080340c2cc006
  | 6, 0, 8 => 0x34060300b07c0060200d0180c32400601008018c809c0060100831c06030006010c6034060300060100803406030c5601008034c40300061ac08034320b09e6010080340630c0060100d018c209c0060103e0180c1740060100d018923040060200d0bc0c2300060100d0180c3000060100803406030bf60c00d0180c000826
  | 6, 0, 9 => 0x34408034060300060101c03406340006010080340c0dc1b6020cf0180c2309460100d018ce3340063303b034060303a601008034020301661aca20340609c8260100d01827174006010080309a0dc006010cb00c0609c0061ac080cc0610c676010080342f2dc0c6010080309a2f8006010080180c3280060103403432030006
  | 6, 0, 10 => 0x1f82601c0603000601008354060300061ac040f8060046760100d0180c1741b6160040200d03037601008034060303561600403406030c263501c03406030006010080342f0640062a8080340c0dc006160040200d030be6010060309a1740060200609c512300061ac040201d03cd360c0080340c0dc00601008018d2144006
  | 6, 0, 11 => 0x1ac040209a2f8dc62a80d0180c1740060100803406030db60200d018d2230006010340340603000601008034da030116010083640603000636008034060301161ac040340611c6760100835c0603000616004020063200c60c00d0180c17400632c3000c0603000601008358060300061ac1e1180603c676020070180c084006
  | 6, 0, 12 => 0x1ac04020061206760100803406084446010e703406030006010340340603025601008034e60300060100d0180c39400639039034060306760700d0180c38c1b60100803406030e26010e103406030e060200d37c060300061ac04018c2268dc6010080340637800616004034060305d60100803406030dd61600432c030180c6
  | 6, 0, 13 => 0x100803040144006010080180c3c0006010e90200d1040060100d030c20dc0060100803406030ef6010080c80c14400601008034ee030006280080340609c006010083b4060309460100d030c22f80063b00d0180c3ac0063a808034060b00060c0e903406030006010080180c14411601008034063a0006160080180c1448c6
  | 6, 0, 14 => 0x10080f8063400060100d030be17400601008034f8030006020070182119c0061ac0803438030f763d8080340603000601008034f50300063d00803406030006010080180c1444461ac0403406124676010080cc0609c0061a4080180c144006010cc0340609c3a63cc08034060300060100d0180c3c83a601008018f10309a6
  | 6, 0, 15 => 0x1008018b71440961ac1c0340609ce360200c0dc51230006010fc034060300060200d0180c3ec0060200d03040230006010fa1180603c676010063200c17400619834034060b00060200d0c80c2300060200d0180c12c0060200d0180c0400060100803406030f9601008034060840060200d0180c230116010cb00c0c0dc006
  | 6, 1, 0 => 0x100d0180c40c0060180c1445d23000616004020330180c6020330182c2846764081c0340603000601008404060300060200d0cc060b00060200d0180c400006010080180c3fc676010080180c14400601008034063f80061ac04034c22f8dc6160a00200d0180c601028034060300061ac0803406030fd60200d0180c230446
  | 6, 1, 1 => 0x10260340609c0060200d0180c23000642c040200d0180c6020b80180c2300060200d0190a3480060110903406004676011080200d0180c6010080340c41c0061f80801c450300060201e0180f2846760200d018b72300960100841806030946010080180c1442560201e0340603c0060100803505030006010080180c410006
  | 6, 1, 2 => 0x100d0180c45c00645808034060300060200d0180c230256280080340c0dc006011150180c45000601008034060311361ac700340609c736010080340644809601008034064440060100d0180c4403a60100d0180c43c006020060310e268006160040200d018d06010080346c09c0062a8080350d0300060100803406430d26
  | 6, 1, 3 => 0x2800d0180c1740060200d0300b1000064781c0180c1440061ac0d0180c4748260111c034060300062ec6803406030676010080cc0c0dc006010cc0340c0dc3a61ac0801c06084676010080350d464e060100d0180c46c0060201e0341d0300060111a034060300061ac08034060849e62a8082e006464676010064607c030006
  | 6, 1, 4 => 0x494080180c1440060100803406490006010330180c1740060100803406031236160040980d0180c60100d0180c4880060100801801144006010080340606400601046034060300064081c0340603067648408034060300064780d0180c1700060100d0080c0003a64800803406030006198080182c14400601008034060311f6
  | 6, 1, 5 => 0x1008034064b40060100d018d01740061ac390cc060306760200d018012300060200d018b702c0960200d01879104006010080352c030006010084ac060300061ac044a80d0180c6010080341d09c006010084a406030676010e1034064a00060100d0180c49c0061ac1c0340c0dce360100d0191809c0064980803406030006
  | 6, 1, 6 => 0x494e103406030006010260340c0dc00601008034060313560100d0180c4d0006020330180c0b0006010084cc06030006010080180c4c89460213103406030006198080340610c00601008035300300060212f0180c4b8006034060310e3080060200d0180c02c0060200d019120b0006010e12e006030676010080340c1003a6
  | 6, 1, 7 => 0x10080344509c0060200d368060300b6160040200d0740c64e0080180c1441760200d0180c4ec0060200d0180c4e80060201e0180c03c0060200d0180c4e41764e028034060301761ac700340c0dc7360201c0343203000616004034064600c60100801c060840061600424c0d018926010080180f4dc0061ad3603406030736
  | 6, 1, 8 => 0x100d0301f1000065180803406514006010080340603144650c080340603000601008035420300061ac080350e2f8dc6010080bc1a0300060100803406504006010080340c5000061ac260cc06030676010084fc06030006280080cc060300060213e0180c2300060200d0180c0b80064f4080340603000601008034064f0006
  | 6, 1, 9 => 0x20330182c19c0061ac300f80603067601093034920dc0061ac3000c060046760201e03406030356010080180c52c0060114a034060300060107003406030006524040200d0180c61a4680180c144676010080350d4640061ac0413806030676010080354803000628039034060300061f80801c060840060114703406030006
  | 6, 1, 10 => 0x201c034060302560100d018b707c0963600d0180c2480060100825c0603c0060201e0180f19c0061ac081400603c676010080340603020601008034065386760200d0180c5341760100d0182a09c0060100803402004006160040200d1140c60200d018f10310e60109900c06004676010080354c0300061ac080182113c676
  | 6, 1, 11 => 0x200d0180c5540060980d0180c0001761ac080cc320b0676010080342f030116160040200d09c3760100803406550006010080340609c356020060300a23000654c04020cf0180c601008034060301660100d0740c1740060100d0180c07c0065481c034060300060200d0182c5440060100d540062480060100853c06030006
  | 6, 1, 12 => 0x100d0180c5740061ac0d0180c2708260115c034060300060100d0180c06000616004034060a80c6160040340609c5d639008034060846760115b034060300060200d0180c5680060115903406030006560040200d0180c60100803406150006010080340c55c0060203b0180c1440060100d0180c558006010340340609c006
  | 6, 1, 13 => 0x11660340603000601008035650300060201e0180c1440061ac080cc060b06765900803406030006010080f8da030006360080f80603000602163034060300060116203406030006020280340603017601068034020300060100d1140c17400601008034060316160100803406031606010080355f0300060100d0180c578006
  | 6, 1, 14 => 0x1008034065b40065b01c034060306760100d09c371740060200d0180c5ac676360080340609c006010085a806030006010080356903000601008034060041661ac080780603c67601008034060305961ac041181d03c6760000801c06084005010080342f030006010080340603168601167034060303a6160040d00d0180c6
  | 6, 1, 15 => 0x5d4040200d018b761ac0801c06150676010085d0060300060100801827144006010080340c0dc35601008034065cc096010280340609c0065c808034060300060200d0180c5c57060100833c06030946010080356f030006010bd034060300065b81c03406030006020060300b028006010060a8c803000601008018c8030176
  | 6, 2, 0 => 0x100800c020300060117a03406030006160040200d0182160117903406030006160040340c0dc5d628008034060b00060100d0180c1743560107203406030006160d80200d0180c6010080181a03000602178034060300060117703406030006010340340c0dc0060203e0180c2300060100803406031766160f30200d0180c6
  | 6, 2, 1 => 0x160040a00d0180c65fc040200d0180c62a8080180c1440061bc26034060300060c0080180c144006010080cc060b0006010080357e0300060117d0340603000607846034060300060200d018272300060200d1140c000176010080180c0283a6010080180c1441b60100d0180c5f00062d86f1b80d0180c60200d0180c5ec006
  | 6, 2, 2 => 0x20070182c03c00601008034066240061ac081580603c67662008034060300060200d0180c2301b601187034060300061ac1c0340603186601185034060300060100803440000dc601008034060318460200d0180c60c0061600402006030516010080780603c006608040200d0180c660408034060300060100803580030006
  | 6, 2, 3 => 0x1982603406030006010080180c0ac00601008034b7100096010060301f028006010080340603011663c040200d0180c6010080340609d23616008034060308c6010460340609c0060118e034060300060203b034060303a60200d0180c63400601008034210dc006010080340663000662c080340603000601008034060318a6
  | 6, 2, 4 => 0x1008034060304460100d658060300061ac080cc0608467601026034450300061a4080340603000601006030c214400601195034060303a6010280340c0dc006010086500603c00601008030be1440060100d018211740060100864c0603000601008034060319266441c034060300061ac1c034060319063600d0180c174006
  | 6, 2, 5 => 0x160041180d0180c60100603051174006010340cc060300061ac0d019180310e61ad9e0340603073601008034066740060200d0180b09c0061ac080cc060b09e60119c034062480060100803432030256020064287c030006010080359b030006010cb0180c6680060100803599030006010080340666000665c0801c45030676
  | 6, 2, 6 => 0x32c030180c2300060100d0180c69c0060200d0190a09c006011a6034066940060100869006030006010080340668da26010082e006030006020063200c230006010080180c0d8006684046800d0180c601008034062dc09603406030c2230006010080340667c0061ac0816c060306760200d030be230006010080340209c006
  | 6, 2, 7 => 0x28008034060840060100d0180c0fc0060100d0180c6ac0060100d018010003a66a8080340603000616008034060300b6020970780603c0061bc080344503000619808034320b000601008034060302560c0080340203000601008035a90300061ac0801c210dc67601008034066a0006034060305d2300060103d03406030006
  | 6, 2, 8 => 0x1ac34034320b06766cc08034060300066c808034060300060101c0342f030006011b1034060300060200d01821000176010086c00d0180c6010cb0342f030006010700340609c0061ac07018211746766bc0d0180c6b8006010460340c0dc0064081c03406030e36160040200d0080c6010086b406030006010086b006030006
  | 6, 2, 9 => 0x360080340634000601008034066e06760100d0180c6dc006010cc0180c1443a60100d0180c6d8006000080780603c0050a00d0180c0001761ac08034061786760100d0bc0c2480061f80803406030256280080180c14400616008034064280c6011b503406030006000080cc060b00056d01c034060300061ac2601c45030676
  | 6, 2, 10 => 0x6f8080340603000619808034060b02561ac080180f17c676160041c00d0180c6020070180c6f4006010086f006030946010080340609c1660100d0180c6edba60100803406004006010086e4060300060201c034060301b60100d0181f09c0060200d0300b0dc00619808034060b00064781c034060300060200d0180c02c096
  | 6, 2, 11 => 0x200d0180c70c0060102603406084006010080340c7080061a46803406030006011c103406248006010080341d0303561ac087000603c6760100d0080c1740061ac0d0180c170e36010cb00c020300061ac1c0180c144e36020330180c2300063300d0180c2303a601008018d0144006011bf00c06030006034060300b174006
  | 6, 2, 12 => 0x10081c40c144006010260180c14400601008035c9030006010700340c0dc00672008034060300060a00d0180c19c1760200d0180c71c006011c6034060300060200d018d0230006034064280c17400616004034060301f6010082e0064a06760200d0180c714006010080340c7100060c0080340603016616004020970180f6
  | 6, 2, 13 => 0x1bc08034060840060200d0187909c0060980d0180c2300060100825c0f0dc0061f80801c060304462b80801c060300060101c0340603011601008035cd030006010cb0340603011601008034060306261ac1c03406031cc6010080300a100006010080342f09c006010080180c72dca61ac700180c1447364e00803406030176
  | 6, 2, 14 => 0x100d0182a030176010080340c0dc1661a468034060306760100803406031d2602061034060300060100d0180c24811601008034380300060100833c0609c94601008034067440060100d0301f0dc006010080187c34800601008019d073c00602006030512200062d9020700d0180c601008035ce030006160040200d018416
  | 6, 2, 15 => 0x10cb00c06030166010080197303c006160045980d0180c61ac2601c060846760109301892144006010080180c03c3561bc28034060300060ec0d0180c0003a6020fa0780603c676020060305123c00601008018b702809601008034067540061ac0402006180676011d403406030006010970180f174006010080180c74c006
  | 6, 3, 0 => 0x100803406031d9624c0d018922300060200d0bc4c030006760080340603017616008034061e40c6198080340608400601008034060309060700d75c06030006010080340c238006010080740c1440061f80801c060300060100d0180c174166010080180c028006160040200d0bc0c6010064600c1440060100803406758006
  | 6, 3, 1 => 0x77c08034060301760100d01841174006010080347a0300060100803406031de61ac080cc2c0dc676160040200609c5160200d0740c23000601008368060300a601008018c810400601008034450840060100d019dd248006011dc03406030006034064600c2300060100876c0603000601008768060300060106803406004006
  | 6, 3, 2 => 0x788a203406030826160080340609c8c60100d0180c7840061bc28034060306760ec0d0180c19c3a61ac330182c1746762800825c0603c006160040200d018d262800803406030206010081140c1440060201c0cc060300061ac080780f0dc676010080f806030116011e0034062480060203b03406030006010460340603c006
  | 6, 3, 3 => 0x201e0340603000601008034067a400601008035e8030006010080344009c006010460341d030006010080343209c006020061e4c8030006010080340679c0061ac1e0180f17467679808034060300060100d0182a0309460100833c0c0dc94679404021e40180c60100d0bc0c174006021e3034060b0006010080340609c116
  | 6, 3, 4 => 0x1ac0d0180c19467601008034067bc006010060a80c1440060100609c51174006010080180c7b800601028034060301767b40803406030006010cf0180c1749461b80d0180c7b0676010087ac0603000601008034067a8096034061e40c174006010080340609c4460200d1140c2300061a4080340609c0060100809c37144006
  | 6, 3, 5 => 0x1f8080180c13c0060200d0180c7d80060100d018d2174006160040200d030406010080340c7d4006010080340609c00601008035f4030006160040200d0c80c6010080340c7cc0060200d09c372300060100803406031f261ac0801c4508467601008034060140060c00d0180c0003a6011f103406030006010080180c7c0006
  | 6, 3, 6 => 0x100d0180c17584601008034060301b6160040180c1445d6010cc0342f0303a60100d0182a2dc0c6010080340609c2567e8080180c7e4006010340180c1440067e00803406030006034060a80c2300060340609c5d230006160690200d0180c6160040200c0dc5160700d0180c0001b6010080180c1443561ac1c03406031f76
  | 6, 3, 7 => 0x1ac0400c02004676010080180c1340060100d0180c7fc00602056034060300060d00d0180c230006160040200d0180c67f808034060300062a808034060300066cc080340609c00601093034067f40060100803440000096160080340c0dc8c60200d0180c2303560c00803406030006010086fc0603c0067f1fb0200d0180c6
  | 6, 3, 8 => 0x100803603030006360080180c1440060700d0180c19c1b60200d0184c0300060100d030401740060100d0c80c17400608c040200d0180c61ac0801c060146764781c0340609c0060700d0180c808006010080340c0dc4460100d0180c174116804040200d0180c61a4080340c0dc0061600d0180c1748c60100803406800006
  | 6, 3, 9 => 0x81c080340603000601008034060320664781c034060301b6010080340c2f800601008034b70dc09601008034060302960980d01c060300060100825c1d03c0060100d0180c174446010460340603035601008036050300061a40d0180c1740060100803406810006021670340603017601008018211440060100c0dc51174006
  | 6, 3, 10 => 0x10080340c0dc256160660200d0182c6010060305140c006010cb00c060300061611e0700d0180c60700d0180c05c3a60200d01a0c82c0061bc0d0180c8286760c008034060040060100d018b71740960200d018212300060340c0dc5d23000601209034060300060103b034060303a6010280180c1440060100803406032086
  | 6, 3, 11 => 0x190043300d0180c64e0080340609c1761ac14034060306760100d0180c174256010e90342a030006020060305123000601008034060320f60a00d0180c23000600028034060301751ac080180c048676160040200d0180160120e034060303a60200d0180c8340060100d0180c1740060100825c060880060100d00c06004006
  | 6, 3, 12 => 0x200d0180c0b0256010460180c1440066440803406030176010030180c84c006010080340634011601008034010dc0061ac080781d03c676198080342c0dc0064781c0340c0dc0060219401c060300062a808034064a067602212034060300060100803406844006010080180c840006010080cc320300068381c03406030006
  | 6, 3, 13 => 0x1ac0807806088676010080cc060300060c5380200d0180c60100878c0603c006010cc034060303a60100d85806030006010080180c8540061f80801c0609c0060101c0f806030006010080180a09c0060200d0180c8500060100d018011740062800803406030006010cb0f806030006010cb00c060040061980d0182c174006
  | 6, 3, 14 => 0x121b0340603000601026034060304460121a0180c8640060100803406032186010550340603000685c0803406030006010080080c144006010e9034060040060103903406030006010080cc06030256020060300b1440060103e0180c2480060200d0180c17c0060100825c0603c3561180d0180c2300066f80d0180c174006
  | 6, 3, 15 => 0x3b034060303a50200d0080c230006010080340688800601008034060322161607e020070180c60101c034060301b6880040200d0180c616004020060300a64e0080340c0dc1760100887c068780060203b0340609c0061f8080cc0603000687408034060300060100d0182a1040060100803406104176010080361c030006
  | 6, 4, 0 => 0x100d0bc2a030006010080342f0301761ac08034060b46761ac080182c0ac6764e00d0180c174176
  | 7, 0, 0 => 0x10080362a0180c001e29494080340603000701008034060319a001c04022280180c03c0071ac303a40d0180c19dc0489c08034060300071ae260200d0180c19dc6b0200d0180c230a571ac040222503037891c6b01008034063a06770200d0180c23067001c7e0100803445030007000040980d0180c0018040200d0180c0022371ac040200d018b7371d020100803406030677
  | 7, 0, 1 => 0x1ac04020320305119dc04020030180c1440071ac0489c0603051209c6b0200d0180c2306d7010cc0200d03037001d97010080340609c6771aca00200d0182719dc040200d018278780070006b1c00d0180c1cda2b1ac040200d0180c71ac040340c308be19dc582d8040200d0180c7190040200d0180c001cb61ac080780d0180c71acec03406030eb19dc6b3a808034060b0677
  | 7, 0, 2 => 0x47808034060308c001c040200d0180c8c00070100d0180c17514001c6b0106e0180c1446771ac04020060322f19dc5801008034060300f71ac080780d0180c34dcb6010080362e0180c701008034060310c371cb61ac04020061f00c7010e10340603067001c6b010080180c3c06771ac040340c3083719dc040222d0180c1440078b0040200d0180c001c6b010080340c0dce37
  | 7, 0, 3 => 0x10088d80d0180c001c6b0100d030be174677010080180c145cf001c0402006030510008271ac040200d0323519de34010080cc060306770100825c0d0740c001c040200d0180c0023371ac040200d0180c8c9c041bc08034064a067701231034060305d001c6b3d008034060306770100d018f10305d19dc6b010080cc0609c6771ac69020060305119dc6b012250180c176247
  | 7, 0, 4 => 0x1ac040200d01a3d371cd401068034060306771ac043840d0180c001ca039008034060306770123c0200d0180c19dc6b01008034060846771ac040200d0180c8edc048e808034060300078e4040200d0180c19dc6b0100d0180c174e378e06b0100803406031c043300d0180c1740072d86b010080f806031c6b010cb00c0c0dc6771ac040203e018d019dc6b0100803406032377
  | 7, 0, 5 => 0x1008034060310c001c040200d0180c1a84471ac040200d0180c901c7501008034060300071ac0803406030fb19de3f0100803406030677010080363e0180c001c041180d0180c19c0070200d8b4060308c001c6b19834034060b06771ac08034320308c19dc08034030180c2300071ae27034060308c209c6b0200d0180c04067701109034060305d19de29010084f806030007
  | 7, 0, 6 => 0x1ac08034060324719dc5801008034060324670000424c0d018920018b68d0040200d0180c7012451a00d0180c19de44010080180c144007012430200d0180c001c040200d0180c908a17760040200d0180c001c040200d0180c7f40070100803406030001cdcb61ac040200d0182771ac089040d0180c19dc6b010080350d09c6771ac08030371448c19dc6b1b80d0180c230677
  | 7, 0, 7 => 0x100803406030a1381c6b0200d0cc060b0677479020700d0180c19dc040200d0180c9286771ac043300d0180c209c6b010080180c1446771ac040200d0182734dc040200d0182c09c0071ac040200d018fe19dcb6010080340c0dc0070200d0180c23000209c000100d019180300060100803406030000e9c6b0102803406030677010080340603000925c6b0100803406032487
  | 7, 0, 8 => 0x10cb0200d0180c059e4c010080180c14467777c040200d0180c001c6b010080180c41067701008034060324e19dc040200d0180c2900072d86b010080180c269c6b0180c1445d230677010080340c03c37001c040206e034060300079346b0100889406031c6b4081c03406030677930b6010080340609dc00010080341d0300061ac04021010180c19dc040200d0180c92c007
  | 7, 0, 9 => 0x1f80803406030001cdc0494808034060300070100803406030001a9cb6010083e80d0180c72d86b0c00803406031c04022510340603000791008034060308c001c6b1f80801c450306770200d0180c02c67001c04020060305186400794004022280180c8ddc6b0201e0340603c6772d804034060305d001c6b0200d0190e09c6770100893c0d0180c001c040200d0182719e467
  | 7, 0, 10 => 0x2d86b2a80803406031c6b2a8080350d030677010080340203067001cb6010990200d0180c71ac04022550180c19dc6b010260340609c677010e90200d3680c001e54010080180c1440071ac08034060308c19dce9360080340603000794c040200d0180c001c6b020b80180c2306771ac0803406428d219dc04034060300f174007010080180c1445d001c040200d0180c2ac007
  | 7, 0, 11 => 0x160040200d0180c0b1e4c0200d0180c2306770100d018ce0305d001c6b011150180c450677964040200d0180c19dc6b0100d0180c43c677010080340609c0005de58010080340609c0070100833c0d0180c251c6b020060310e26867795c6b0100803406031c00160040200d018276010083e80d0180c34dc041bc084f8060306771ac040200d1b02719de560100803406030007
  | 7, 0, 12 => 0x200d0190a03067001c040200609c512846771ac080780d0740c19de5c01008034060300071ac04019181f00c19dc04020970180c03c0071ac04020064a05119dc6b0100d0180c45c6771ad160200d0180c19dc040200d01827144007010d80200d0180c001e5b0100d0180c1740070119c0200d0180c001d97010080340c0dc6771aca00200d0303719dc049680803406030007
  | 7, 0, 13 => 0x1aca0034060305d19dc6b4781c0180c1446771ac040200d01827985c6b0111c03406030677980040200d0180c19de540200d0180c23000701008034060325f19dc6b010080cc0c0dc677010e90200603051001c08034060305d230007000040200d1140c0018040200d0180c000167010089780d0180c19dc6b01008034060325d701008034060310c19dc6b0100d0180c46c677
  | 7, 0, 14 => 0x1ac08034064280c001c6b0100803406032667010081a00d0180c381c0454808034060300071ac041180d0180c19dc6b4840803406030677994040200d0180c19dc040200d0180c0026470201c034070180c001c6b4780d0180c1706771ac0803406032631cde621bc08034060306771ac040d00d0180c279c04020cf0180c1440071ac66020060b05119dd970100d0180c174677
  | 7, 0, 15 => 0x950aa0200d0191919dc6b01008034060326970200d01827230a119de50022280180c2306772d86b010080340c2f9c6b0200d0192823067701008018b70300a001c04022280180c1440071ac040cc060305d19dc6b010080340603268701008036670180c001c00010b9034060300062d8040200d018f1031c6b0100d0180c4886770100803406348a119dc6b0100801801144677
  | 7, 1, 0 => 0x126d0200d0180c001ce90200d0180c2300071ac04034064602719dcb61ac0403406030c2701008034060326c001c04021e3034060300071f8040200d01821001c6b9ac080340609c7370100803406030009a9c0001008034270dc0061ad260200d0180c19dc580100803406030177162580100803406031c041c00d0180c19c0071ad25020060305119dc040221f03406030007
  | 7, 1, 1 => 0x10080362d0180c431c3101008034060300071ac040200d0303734dc6b0200d0180c9c46771ae700200d0180c19de6f0100803406030007010080340c0b037001c6b010080341d09c677160040200d0180c145c6b010e1034064a0677010080340609d45001cb6011090200d0180c7011090200d018d019dc040209703406030357940040200d0180c001e6e1ac040200d0180c7
  | 7, 1, 2 => 0x10080340603276001c6b012750340603067700004034060a80c00186b0107003406030007000040340609c5d00180426408034060326171ac08034060048c19dcb61ac0432c030180c79d0040200d0180c19de730100803406030007930b6010080340c0ddc040200d018279c800728008034060300f001c0803406031712300071ac300200d0180c985c0833c0d0180c230007
  | 7, 1, 3 => 0x1ac080340c4383719dd1e0201c034060300071ac0d0180c438c219dc040200d0303719e4670100825c0603c67001c7e010080180c1440071ac08034060300b19de781bc08034060306d79dc040200d0180c001c040200d0180c2846d70200d8a0060308c001c6b01008034064b46772d86b0100d0180c175c6b0100d018d017467701008034060308c001c040200d0180c104007
  | 7, 1, 4 => 0x1008034060327b19dc6b010084cc060306779e06f0200d0180c001cb61ac080180c1448c70100803406030a1001e4c2d804034060305d71ac660200d0184319dc04034060301f19c00701008034060327a19dc6b0212f0180c4b86771ac04034060305d34dc6b0100d0191803224701008036280180c8ddc040200d0180c9e40070100d0180c0b05d001c6b01008034060306a7
  | 7, 1, 5 => 0x1008034da01841001c04034060305d19e4671ac04020070182119dc00160040200d030376000040200d0180c0d586b010080180f4dc677010080340609c00251c04020fa0341d030677010080340603017025c040227d034060300071ad253840d0180c19dc6b010260340c0dc6771ac04034060313419dc040200d0180c9f0007010080340603067059c6b020330180c0b0677
  | 7, 1, 6 => 0x1f808034060308c001e54010e103406030677a08040200d0180c001c040200d0c80c2846771ac08034060313b19dc0489c0d0180c2848271ac08034060313a19dc040200da040609c0071ac08078060300f19de5401008035190dc677a00040200d0180c001e7f1ac040227e0180c71ac080700d0c80c19dc040200d030370001771ac0d0180c4385d19de58010080340c0dc007
  | 7, 1, 7 => 0x1ac040213f0180c19dc0016004034060305d61aca0020330180c19dc690200d0180c2846771ac084f8060308c19dc04020cf0180c000947408040700d0180c19de781bc6e034060306770100803037144a119dc041b80d0180c284677a14040200d0180c001c040200da10060300071ac040200d1142719dc040200d03037144007000040d00d0180c001804a0c080340609c677
  | 7, 1, 8 => 0x1ad430200d0180c19dc040200d0180ca2c007010080340603000a29c040200d0180c00170795004034064645d19dc6b01008035420306771ac040200d01928a25c040200d0180c001a271ac08a200d0180c1cdc040216c034060306771ac040200d0314019dc6b01008034060328770100d0180c1740005de580100d0180c1740071ac040200603051279c040200d01a86030007
  | 7, 1, 9 => 0x100803406030cd001c0402006030271440075b8040200d0180c001e8f1ac040200d0180c71ac7e020070182119dc6b010b90340609c6771ac0451c0d0180c19dc040200d0184119c007010083b40d0180c001c041bc080340609c0070100d0180c1445d001c6b5180803406514677a386b0100803406a35c082880d0180c2846771ac040200d03037985c040200da3006030007
  | 7, 1, 10 => 0x1ac0432c030180c985c5801008034060309471ac04020060314b19dc040200da4c060300070100859c0d0180c001c08034068300c2300070100d018f14600c19dc6b01070034060306771ac040200d4351919dc6b0100803406032927010080340603291001c040207d034060300071aca00e40d0180c19dc040200d0180c9080070100603051174a119dc040200d0180ca40007
  | 7, 1, 11 => 0x1008a540d0180c19dc5801008036810180c71ac1c0340603073209c6b0200d0180c2309e701008034b80180c001c6b9ac080340c0dc7371ac0424c0d2483719dc6b0100d0180c1766172d9970100803406031c0470408034060300072d86b2800803406031c08034da018790300070200d03037230a119dc040200d0180ca500070100803406031ea001e29010080340609c007
  | 7, 1, 12 => 0x100803406031bb001c6b010080340200467701008036990180c001c040200d0bc0c19c0072d86b010080cc06031c0402068034060300070100803406030d2001e781bc08034060306771ad250200d0180ca25e9801008034060306771ac040340603297209c040200d0180c2846770100825c0603051001c04020fa0340603035701008034060300b001c6b0100803406032967
  | 7, 1, 13 => 0x1ac04035500189219de540100803406032897010080369c0180c001c6b0100853c06030677010080369b0180c001c6b0100803406a18dc7000040200d0182100186b9ac0d0180c1747371acd8034060309219dc000100d030371740061ac04020970180f19dc08034060302c000177000d80200d0180c00180d0180c1748c2846770200d0180c09c8c001c6b0100d0180ca68827
  | 7, 1, 14 => 0x10080369f0180c001d0201008034060301b70200d0187903067001c6b0100d0740c17467701008034060329e001c580106f0200d0180c7010080369d0180c001c04021e203406030007198040200d01827001c6b0100d0180c07c6771ad520700d0180c19dc6b0200d0182c5446770101c03406030000e9c58010080180c14400701008034062dc27001c0432c0d0180c0003a7
  | 7, 1, 15 => 0x40a00d0180c00186b01008034065506770200d0180c232a2001c040200d0180c2500971a4081a00d0180c19dcb61ac040200d018d0765c040980d0180c19dcb61ac040200d4340c70100803406030a5045c040200d0190a03000702097034060308c001e6b01008034060300070100833c0603067251c04020fa0180c03c67701008a840d0180c001c040200da8006030007
  | 7, 2, 0 => 0x1ac040200d0180c619ea70100d0180c17467701008034067400c001c6b010340340609c67701008036a60180c001c0489de203406030827010080182714467001c04a9408034060300072d86b012a403406031c00010080180c1440061ac040213e0180ca25c0403406030920003a7010080340c0dc00251c040200da8c060300070100803406030006e9c588a4040200d0180c7
  | 7, 2, 1 => 0x100d0180c17400251ea9010080340603000701008034068f427001cb601008034060324670200d0180c2320b001c6b0200d0180c568677012a80200d0180c19dc040200d01928284677010080340603000045c6b01159034060306774e0040200d01827001c6b0100803406150677012830200d0303719dc040200d7900603000716008034060308c001c040210603406030007
  | 7, 2, 2 => 0x100da04060305d001d1e0700d0180c284677408040200d0182719dc6b0100d0180c57867701008036280180ca25c5801008034062dc0c7012ac0200d0182719dc040200603051000097010080340634867001c6b0100d0180c5746770100803406032ab001c08788a203406030677160040200d0180c1d1c6b010080180c146aa71ac045700d0180c19dcb61ac08034060310e7
  | 7, 2, 3 => 0x10080340603000111c040201c03406030007012270200d01827001cb61ac040980d0180c71ac040200d0180c909c080340609c8c19c007abc040200d0180c19dc04a0c0d0180c17467700008034060308c001aae0100803406030007010cb0200d0180c001c04020682e006030677160660100803406031ead010080340603067719808034060b0a119dc6b0100803406104677
  | 7, 2, 4 => 0x1ac040200d0180c641e54010080350d4646771acd80203e0180c19dc6b010082e006030e071ac040200d0180cac9c040200d0180cac40071ac045880d0180c19dc04022b003406030007010080340603000371c04020068f40c2680071ac041a00d0080c19dc040200d018012846771ac04034450305d19dc0424c080180c144007010971180d0180c001c041bc080340c0dc007
  | 7, 2, 5 => 0x10080340603022001c6b0100803406ad64971ac08034060308caa9c04021e20340603067716004021a003406031c040200d0180c248007010080340603000295c58010080180c1446771ac08078060305119dc6b01008034063480074940803406030a119dc040200d0180cad0007644040200d0180c001c6b59008034060306770100803406032b319dcb6950040200d019197
  | 7, 2, 6 => 0x1ac040200d018278edc040200d018b70000971acd80200d0182719dc6b010085a8060306778a4aa0200d0180c19dc040200d0180c1b40071ac040200d018278ddc584e0040200d0180c71ac040200d0180caddc040222e0180c1446770006b020070182119dab61bc08034060306772d8040200603051285c6b010080342f0306770200d0180c23000025c041bc0d0180c174007
  | 7, 2, 7 => 0x1008034b703037001c6b0200d01879030677000041180d0180c0018004081c0340603067601008034060b00f001c084bc0d0180c23000701008034062dc0c025e560200d0180cae067701008034067740c001c0402115034060300078a404034060305d001c040200d8b4063480071ac040200d0196d19dc930200d0180c230007160040200d01a3d031c6b0100d09c37174677
  | 7, 2, 8 => 0x1ad720200d0180c19dcb60200d0180c230a171ac0403406aec9219dc040200d0180c19c1171ac7e020070180c1a9c66010080340c0dc0071600489c0803406031c6b010080356f030677011950200d0180c001c6b010bd034060306770121a0200d0180c001c580200d0180c230677010080353e0180c001c6b5b81c03406030677ae8040200d01827001c040200d0180cae4007
  | 7, 2, 9 => 0xa000803406032a219debd010080180c1440071ac04021740180c19dc6b0100801827144677010080343203067001cb61ac04034064600c7012270340603000209c040200d0180c000257010080340603213001c6b0100803406ac4dc7010080340609c000e9cb61ac0424c0d0189271ac040200d0180caf1c080362e0180c2306771ac04020068f49a371c04021e003406030007
  | 7, 2, 10 => 0xb00040200d0180c19dc0432c08034060040071ac085e00d0180c19dc6b01177034060306771ac040d00d0303719dc040200d0180c19c4471ac080f8060308c19dc040200d01abf0300071a4080340603067001c660100d0180c1740071bc08034060302c001c040200d0180caf8007010080303714467001cb61ac040200d0740c70100d018b70305d001c040200d0304019c007
  | 7, 2, 11 => 0x8034060300b0018040200d0180c4c80071aca00200d0182c19dc082880d0180c19c0071ac080700d0180c279c6b01072034060306770100803406030a1b15c040200d8f40c2f800765c040200d1140c19dec401008034060300070100803406032c319dc04021e2034060308271ac040200d0180cb09d38010080340c0dc007010080340603000b05c6b0106e034060306d7
  | 7, 2, 12 => 0x1d4580100803406031c6b010080cc060b0677408040200d0180c38dc040200d0180cb1c0071ac045f40d0180c19dc6b0784603406030677000040200d0080c00186b0200d01827230677010060305117467001c040200db18060300071ac08034060317b19dc040200d01c06030007010080363d03037001c6b0100800c020306770100d01a3d030c2001c6b0117a03406030677
  | 7, 2, 13 => 0x100d01a3d0305d001c5801008034060303a71acaa020060305119dc04264080180c14467701008034062dc67025c6b1bc2603406030677012270200d03037001c080340c0dc8c19c0074e004034060305d001c6b01008b24060322479e0040200603051001c04020fa0180c1446771ac30020060305119dec81ac040200d0180c7010080180c46451001c58ae8040200d0180c7
  | 7, 2, 14 => 0x1ac040200d0180c1b5c040200603051001ca701008b2c0d0180c001c6b62008034060306779100403406032ca19dc0d0180c1748c19c00701008034064302719dc660200d0180c0b00071ac046140d0180c19dc000200d0190a030006010080340603067001c6b0200d0180c60c6771ac040201e0180f19dc04020b80180c19c0071ad810200d0180c19ddb40100803406030007
  | 7, 2, 15 => 0x1f80801c06030a119de780200d0180c230007020fa034060308c19dc0803406031192300071ac0801c060b00f19dc6b01008034066246776bc08034060308c001c040200d0180c004007010080340603000b35c7e0200d01c060300071ae272880d0180c209c040200d018790300072d86b0100803445031c040200d0180c02800701227034060305d001c040200db3006030007
  | 7, 3, 0 => 0x1ac04034068f4c2371c6b0200d0180c634677b48040200d0180c001c040200d0180c002d1701008034062dd19001c6b01008034210dc67726408034060308c19dc040200d0180cb400071ac040200d0198c19dc6b62c0803406030677b3c040200d0180c001c6b010082e006030007478040200d0180c001c040200d0180c19c257b38040200d0180c001c6b010080340c0de377
  | 7, 3, 1 => 0x1ac660980d0180c19dc041a01c034060300071ac04034060305d8ddc6b010080180c0ac67701008034060308b001c040200d0180cb5c6770100887c0d01827001c000107003406030006010cb1a00d0180c001c040200d0180c002d671ac040200d0180cb55cb61ac042e40d0180c71ac040200d01ad419dc04b4c0803406030007424d80200d0180c19dc6b010460340609c677
  | 7, 3, 2 => 0x10cc0200603051001c6bb64040200d0180c719804020330180c001c040200d030370003a71ac04021940180f19de441a408034060300071ac040200c2f85119dc6b0100d01821174677012d80200d0180c19de50010080340609c00701008034030180c001c6b3600d0180c1746771ac0489c0d0180c209cb61ac040200d09c377010088c40603051001c04020063c40c144677
  | 7, 3, 3 => 0x1ac080190a1f00c19dc04b7008034060300071ac040200d66c0c19dc040200d0180c73c0071ac0432c060319a19dc04424080180c144677010680340603092001eba0100d0180c1740071ac040200d0199819dc04022db034060300071ac04035960180c19dc040200d0180c286da71ac040980d1140c19dc6b1a408034060306771ac040180c3085119dc6b010080180c144e37
  | 7, 3, 4 => 0x1ac040180c1445d19dc088c40d0180c2300070200d018f10308c19dc6b010340cc0603067719808034060b067001d1e0700d0180c19c0071ac040200d0199d19dc04034060305d0003a7010080340603000b75c000100825c0603c006684040200d0180c001c6b0119c03406248677010fa1180d0180c19dc6b010080340609e8972d86b0100d01827175c040200d01827230007
  | 7, 3, 5 => 0x1ac040200d0199f19dc6b0200d0180c230e370100803406032e0001ccc0200d0180c230007000040200d0180c0598040200d0180cb7c007010080340600467001c040200d018272840074e008034060300005de50010088a0060300071ac080340c2f88c19dc6b010080340209c677011fb0200d0180c001c040200d0180c286aa700004034060301f00186b0100803406032de7
  | 7, 3, 6 => 0xba004022280180c19dc04b9c0803406030677010e90200d0180c045c58940040200d0180c71ac04020b80180c19dc040200d0180c6f40071ac04020060303619dee601008034060300071ac040200d01ae519dc6b01008b9006032247010080180c146e319dc040200d0180c002e2794c04022280180c19dc040200d0180c68c0071ac040200d0180cb85c6b03406030c2230677
  | 7, 3, 7 => 0xbac040200d0180c19dc04020060300f1440071ac040200d0180c731c6b1ec08034060307371ac040200d019a819dc6b034060305d230677010080340c430be19dcb61ac040d00d0180c70100803406030c2001c04ba808034060300071accb00c060308c19dc6b0200d0190a09c6771ac046980d019a519dc6b01008690060306772d8040200603051001ee90100803406030677
  | 7, 3, 8 => 0x10080340603219001c6b020970780603c677010080340609c00689c6b1bc0803445030677012f00200d0180c001c6b19808034320b067701008034060304f001c6b0c00803402030677bbc040200d0180c001c04020061f00c2846770100803406030a1bb9c5801008034060308c7010080340c4303719dc04034060310c308677012ed0200d0180c001c040200d0180c002ec7
  | 7, 3, 9 => 0x1ac041180d0303719dc040213e0180c19c007950040200d0180c001cb6408040200d0180c701008034063c40c1cdc0001008034061040061ac04021ac0180c19dc6b0100803406032f27010080343e0180c001c040200d0180c1740071ac0402006032f1891d9701008034060846771aca00200d0182119dc042640803402030677010cb020030180c001c6b6a80803406030677
  | 7, 3, 10 => 0x200d0180c03c8c001c6b01008bd80603067701008036f50180c001c6b6cc08034060306771adb20200d0180c19dc6b011b103406030677012f40200d0180c001c041a4080340603000701008034060328d001c6b010700340609c6770100d0180c4305d19dc040700d0180c24800701008036f30180c001c6b6bc0d0180c6b86771ac08034064280c891cb60200d0180c230007
  | 7, 3, 11 => 0xbf4040200d0180c001c6b010084f80603000794004022280180c19dc040200dbf006030007010990200d0180c059e50010080340c0dc0071ac046d40d0180c19dc040200d0180cbec0070200d01a3d0310e001c04022fa0180c1440070006b020330182c19d86b0100603051be46770100803406032b5001c040200d0180cbe0677bdc040200d0180c001c6b6d01c03406030677
  | 7, 3, 12 => 0x2d86b3600803406031c040200d0180c0009e71acd80200d018d019dc6b0100d0180c6dc6771ac0403406031b619dc001ac080780603c6762d86b3d00803406031c00010080342f030006010081a00d01827001de5010080340603000701008037000180c001c6b0100803406032ff7012fe0200d0180c19dd97010080180c1446771aca0020060305119dd380200d0180c19c177
  | 7, 3, 13 => 0xc08040200d0180c001c6b01008034060046771f8040200d0180c111c000200d01879030006010ae0200d0180c001c040230103406030007010080180c268a119dc040200d0180c5c400701008035d70180c001e500100d0180c1740070100833c0d0180c001c6b19808034060b06772d86b0100803406085c6b4781c034060306772d86b0100d03037175c040200d03037230007
  | 7, 3, 14 => 0x2d86b010080180c145c6b01008018d01446771ac046fc030180c19dec4010680340603067701008037050180c001c0001008018271440061adbe0200d0180c19dc04034060305d230007c10040200d0180c001c040200d0180c27825765c08034060308c19de6b010080340609c00701008036280180c001c6b020070180c6f467700004020cf0180c251b031ac040200d0180c7
  | 7, 3, 15 => 0x1ac08034060330a19dc6b1a4680340603067701008c240d0180c001c6b011c1034062486771f80801c0603067001c6b0100803406033087010080180c02867001c04020060302c144007160040206803406031c6b0100d0080c174677013070200d0180c001c04020973e80603c6771ac0432c030080c19dc04020060300f0009471ac080cc060308c19df060100803406030677
  | 7, 4, 0 => 0x10080180c14467919c040200d0180c4dc007000040200d018d200186b01008034060330d71ac040200d031c419dc7e0100803406030007010080370c0180c001d381bc0803406030007c2c040200d0180c001c6b0200d0180c70c677010cc0200d0180c0e9c040200d0180c05c947930b6010080180c145c08034060308c4b80071ac040980d0182119dc6b01008034320309e7
  | 7, 4, 1 => 0x1626b0100803406031c6b72008034060306775d4040200d0180c001c6b0113603406030677c3c040200d0180c001c6b0101c03406030a571ac047180d0180c19dc040201c0340609c0072d86b0200d0180c231c6b0200d018d02306771ac040200d01827909c6b034064280c1746771ac0432c0d0180c295c000200d01827230006010cb0200d01827001f0e0100803406030007
  | 7, 4, 2 => 0x960040200603051001c040368c0180c174007c54040200d0180c19de4c2d808034060308c700058010080180c14586b01314034060306770100889406030a1891cb61ac043840d0180c70200dc4c060308c001c0402312034060300071ac04098060305119dc6b010700340c0dc6770200d0180c0b08c001f1101008034060300071ac0402006c400f19dc040200d01827000dc7
  | 7, 4, 3 => 0x950040200d0192819dc08034060308c19e4670100d0180c174cd001c080ec0d0180c19c007160040200d79006031c040200d01a0c03000795004020064645119dc6601008034060b0007478040700d0180c001c6b0201c03406030e37010087880d0182719dc6b01317034060306771ac040340603092295c6b0100803406033167010080340624827001c040200603051000177
  | 7, 4, 4 => 0x1ac080180c1448819dcb61ac041180d0180c71ac6f0200d0182119dc6b0100d0180cc606772a8081a00d0180c19dc040700d00c060300071ac26034060308c19dc0432c0d00c060300071ac040209703c3719dc040200d0180c10c0071acae020070180c19dccb0c008034060300071aeef0700d0180c19dc6b01008034060309e701008034063200c001c04020680340c0dc007
  | 7, 4, 5 => 0x1acaa0200d0180c381c580100803406030dc795008034064648c19dc041a00d0180c1740070200d0180c2300005de580200d0180c230007000040200d0180c045858010080700d0180c71ac040200d019d119dc040200d0180c09c0071ac04020061f0d219dc040200d0180c003197000580200d0180c231858010cb0200d0180c765c040200d0180c1a9c6b01008019d073c677
  | 7, 4, 6 => 0x40200c0dc510018580100803406030927010080342f0180c001c080780d0180c19c007000040200d0304000186b011d4034060306770100d00c0603092001c6b010970180f1746770200d0180c1448c001c6b010080180c74c677010080980d0180c001c0001008034320300064e06f0200d0180c19de6b010080340c0dc00701008034060331a19dc0403406031bb174007
  | 7, 4, 7 => 0x1008034da01827001c6b1f80801c06030677010080340603000c6dc6b010080180c0286770100d0180c1769e001c0001008034060304461ac081c00d0180c1cdc6b010064600c1446771ac040200d019d619dc6b1f808034060309e7000690200d0180c001804020970340603000701008034060300006dc6b9ac080180c1447371ac0424c062485119dc6b0100803406031f77
  | 7, 4, 8 => 0x1ac660200d0182119dc6b010080f806030a57010080f80603067001c580100803406030007000040180c1445d0018040200d01c0609c0071ac1c035d70180c19dc040231f034060300070100d0180c174006e9c04c780803406030007010080371d0180c001c040200d8a0064a06771ac040201d0305119de6b0100d0180c17400728c040200d0180c001c040200d0180cc70007
  | 7, 4, 9 => 0x10080700d03037001c6b0100876c060306771ac04021da0180c19dc6b010080340c0de4271ac041a00d0180119dd38010080340603017701008037220180c001c6b24c0d01892230677000080340c0dc8c00180432c080340c0dc007010080180c72c51001c040200d8b80603000701008037210180c001cb61ac040200d0080c701008034060320b001f200100803406030007
  | 7, 4, 10 => 0x10080340603000c95c040200d0180cc90007010080180c14400251c6b010080340609ca57010080340609c67001c0001008034060300061ac080341d0308c19dc66010340340603000700004020b80180c0018040200d03037000dc71ac040200d1142119dc040200dc8c060300071ac660200d0182c279c0001008034062dc0961ac047700d0180c19dc6b034064600c230677
  | 7, 4, 11 => 0x1ac040200d0180cc9dc040700d0180c1740071ac04034060305d909c04021e20340c0dc6771ac047800d0189219dc6b0203b0340603067701008034064600c001c00034060305d230006010080340c24837001c0432c0d0180c1740071ac041180d0180f19dc6b010080180c268dc73b0040200d0180c001c6bc980803406030677010930200d01892001c04022280180cad0677
  | 7, 4, 12 => 0x160040200d01c06031c040200d0180c0000977e8040200603051001c6b010081140c14467701008034330180c001c6b0100803406033297010691a00d0180c19dd1e010080340609c0071ac08070330180c19dc0001008034060302560100d0180c17400371c04a0c080180c144677010080340603202001c5801008034da0180c701008a040603051001c040200d0180cca0007
  | 7, 4, 13 => 0x10cb3a40d0180c001c6b79808034060306770106f0200603051001f2c01008034060300070c0080340603067001c0424c08034060300070200d0180c23000251c6b021e3034060b0677011e2034060305d19dc08034060308c6b8007010080180c14400cadc04034060309217400701008034060306706dc6b01008ca8060306770100803406030eb001c6b2800825c0603c677
  | 7, 4, 14 => 0x1115034060305d001c040200d0180ccb80070100803406032b8001c040232d034060300070200da04060308c001caa0200d0180c19c0071ac041180d0740c19dc042580803406030007010e90700d0180c001c6b0100d019180307371ac040200d0c82719dc7e0100801c060300071ac040200d019e719dc040200d00c0609c0071ac0489c0d01827209c040212f03406030007
  | 7, 4, 15 => 0x10990200d0180c001c046980803406030007cc0040200d0180c001c043a40d0180c2480077f0040200d0180c001c04020fa03406030007010081f40d0191919dcb69e06f0200d0180c72d8040200d0180c285c6b01008034060332f71ac08034450308c19dc6b1a4080340609c6771ac04020270dc5119dc5801008034060306771ac080780d0180c19dd1e01008034060301b7
  | 7, 5, 0 => 0x1ac047c40d0180c19dc04020da018c80300071ac040200d019ef19dc6b0100609c51174677013320200d0180c001c6f0200d0180c2300071ac0402006031ee19dc040200d0180ccc4677000660200d0182c001858478040200d0180c70100803406030170e9c004781c034060300062d86b0100825c0603dc04021bc034060300071acaa0200d0180c001c6b7b40803406030677
  | 7, 5, 1 => 0x100d0180c176c319dd460100803406030007010080340603335001c040203b03406030007198040200603051001c04034da0180c1740079e0041b80d0180c001c0402006030517e400701008018b703051001c040200d019a309c0071ac08034270dc8c19dc040200d0180ccd06771ac040200d0180519dc040200d01c0c0dc007000040200d01801001b330100803406030007
  | 7, 5, 2 => 0x100d0180c30867001c04a0c08034060307370201c034060300005dc040200d0180c000e371ac7e020060304f19de29010e1034060300070100d01c060305d001c6b0200d0180c7d86771ac04034060333719dc6b0100d018d2174677013360200d0180c001c040200d030be19c0071ac040200d031f519dc6b010080340609c6771ac04020b80182719dc5801008034030180c7
  | 7, 5, 3 => 0x10cb00c0603067001c6b010080340c2f80074e0040200603051001c08034062dc0c2300071af1e0700d0180c19dc040200d0180c4e40074e0040a00d0180c001da1160040200d0180c71adfa02006031f919dc6b010340180c1446770100803406031ec001c6b7e0080340603067701008018c803067001c048380803406030007011090200d0180c295c6b0340609c5d230677
  | 7, 5, 4 => 0x1ac04021bf0180f19dc040201e03406030007010081a00d4340c19dc046bc0803406030007160047ec0803406031c040200d0180cce8677000040213e0180c00186b0100d0180c30800701008034060a80c001c04034060305d19c00701008037390180c001c040200d01827174007478040200d03037001c04ce00803406030677390040200d0180c19dc660200d0180c230007
  | 7, 5, 5 => 0x1ac34034060308c19dd1e0100d0180c174007010080373b0180c001c040200d01ab509c0071adfe0200d0180c19dc080180c1448c19c007010cc03406030000e9c6b2a808034060306771adb30200d0182719dc0426408034060306771ac0424c0d019fd19dc040200d01912030007010e90203e0180c001c040200d0180c304007010083e80d0180c19dc6b0c00803406030677
  | 7, 5, 6 => 0x100d00c060305d001c6b4781c0340609c677010080d00d0180c001c6b010088b4060309a71ac1c034060320219dc040200d0180c90a467010080340603000729c043a4080340609c0071ac690200d0303719dd380200d0180c23000794004022280182719dc004e008034060301760200d01c060302c001c6b0205603406030677010080340303037001c6b012270340c0dc827
  | 7, 5, 7 => 0x10080362801827001c0402194034060300070100803406030d0001c040200d0180ccf400701008034060314d001f3c01008034060306771ac69034060305d19dc6b01008034068106771ac04020060845119dc6b0100c0dc511746771ac040200d80c0c19dc6b360080180c144677160040200d0180c175c6b0100d0c80c1746770100833c0d01827001c040200d0180c0e8947
  | 7, 5, 8 => 0x10080180c144000e9c6b0100d0180c308677d04040200d0180c001e540100803406464e0701008037400180c001c6b81c08034060306771ac04020b80303719dc043300803406030007010080370501827001eba010080180c144007cfc6f0200d0180c19dc040200d0180ccf8677010080340603114001c001a468034060306761ac26034070180c19dc6b0100825c1d03c677
  | 7, 5, 9 => 0x10300200d0180c001c043300d0180c19c3a71ac300200d0180119dc6b0100d0180cb1f4371ac08034060848c19dc6b0340c0dc5d2306771ac04020063200c19dc58010e90200d0180c7d08040200d0180c001c001f80801c060300061ac048240d0180c19dc08034062dc0c02c00700004020060300a0019e5160040200d0180c7280080340603067001c04020cf8a006030007
  | 7, 5, 10 => 0x10080340c0dc5d001c040200d0189203c007010080340603344001c6b010084f80609c677010aa0200d0180c001eba0200d0180c2300071ac04034060305d19dc6b0100825c060886771ac04034030180119dc0426408034060046771ac042e0060305d19dc580100833c0d0180c71ac0432c030180c19dc04020330180c19c0071f8040200d01827001c6b0200d01a0c82c677
  | 7, 5, 11 => 0x80ec0d0180c0018040202803406030007020970780d0180c001c040200d018b70303a7010080340634067001c040200d0180cd20677010080340603347001f460100803406030677010080340603151001f041ac04d140d0180c71bc080700d0180c001c6b02006030512306770100803406032e319dc08034060308c0003a7160040200d8a006031eb60100803406030007
  | 7, 5, 12 => 0x1008034063380c001c04020cf8a0060306770100833c0d03037001c6b198080342c0dc6771ad1e0700d0303719dc6b0219401c060306771607e0100803406031c04020060310c1446778d0040200d0180c279c6b02212034060306770100803406030a1d29c6b0200d0180c438dc71ac040200d01827279c6b010080cc32030677950040200d01b4919dc040200d0180c03c007
  | 7, 5, 13 => 0x1ac0432c030180119dc000201e03406030006010cf034060305d001c6b1980d0182c17467701008036fa0180c001c040980d0180c19c007198080700d0180c001c6b0c0680340603067701008034060334b19dc040200d8a00c0dc0071ac04118060305119dc0424c0d0180c248007010e9034060305d001c6b010030180c84c6771ac040200d0043719dc040200d0180c694007
  | 7, 5, 14 => 0x100d018b70301f001c04036280180c1740071ac7e020070182719dc6b0101c0f806030677940040200603051001c6b0200d0180c8506771ac04034060045d19dc6b1c00d0180c19c7371aca00200d0180c19dc040200d0180c8780071ac0432c3e0180c19dc04020970340609c0072d86b0106e03406031c040234c034060306770200d0180c4308c19dc040200d0180c002467
  | 7, 5, 15 => 0x160040200d0180c09dc040200d0180c4b80070134d0200d0180c001e5401008034064640071ac08034060308c9a1ebd010080180caf86771ac040f8060309219dc0402006030512300071ac08034060305f19dc7e010080340c0dc007160040200d01827001c00010080f8060300061ac46034060308c19dc6b6f80d0180c1746771ac04020330180c19dc6b0100878c0603c677
  | 7, 6, 0 => 0x10cc1a00d0180c001c6b1f8080cc060306771ae1d0200d0180c19dc6b0113e0180c174677010930340624867001c580100825c0d0180c71ac04868060321919dc7e0100d0180c174007000040200d0182700186b010082e10d0306771ac040200d0180cd39c0402046034060300071ac04020020305119dc6b010e90340600467794008034060308c001c6b0103903406030677
  | 7, 6, 1 => 0x10080340c09c37001c0424c080340609c007d446b9ac0803406031c000c008034060300061ac04034060335019dc040200d0180c19e467000040200d0180c06d86b0200d0080c230677010080340609c00025c6b010080340c0dc9e71ac040200d01a2219dc040200d0740c19c00701008037130180c001c040200d0180c0b00071ac040221f01a1e19df4f0100803406030007
  | 7, 6, 2 => 0x54c040200d0180c001c0402353034060300072d8040200d01827285c6b010080340603352701008034060300005de580100803406030007160040200d0182719dc6b0201e0340609c67700058010080340603186b010080346c0306771ac04034060305d279c002a808034060300061ac040980d0180c19de800200d0180c2300071ac66020330182c19dca00100803406030007
  | 7, 6, 3 => 0x100803406030000d5c6b01089034060306771ac08034060308819dc5801008034060300971ac040203e0182719dc040200d1140c19c00701008037550180c19dc04698080340609c0070200d0180c230005c1c6b0107f034060306771ac7e020070303719dc040200d0180c144007010e90200d018d0001c04d5008034060300070100825c0d03037001c040340603027174007
  | 7, 6, 4 => 0x1ac040340c2385d19dc00010080340c2f80061ac08034060302c279d46010080340609c0071ac040200d0188d19dcb61ad250200d0180c701008034065cc0c001c7e0200d0180c0001770100d368060a80c001c040200d368060301771ac7e01c060305d19dc58010930200d0180c70100801c060300f001c0425c0d0180c174007160040200d03037001c040200d0180cd58007
  | 7, 6, 5 => 0x100d0182a03067001c040340609c5d19c00700004034060305d00186b0200d01c060846771ac040209d0180c19dc6b010080340626c6770000432c030180c001804020067400c1440071ac0825c0603c8c19ddfc160040200d0180c7010080340603145001c0001008018c8030006330080ec0d0180c001c040200d09c3719c0071ac0424c0d0189219dc580100d0180c174007
  | 7, 6, 6 => 0x10cb0200603051001c0424c080340c0dc0071aca00200d0e00c19dc6b0200d0180caac7371ac0803406030a819dc6b01070034060307371ac042980d0180c19dc040200d0180c72c007d64040200d0180c001cec0100d0180c1740071ac300200d0182719dc040200dd6006030007010080340603357001f33160040200d0180c7010080340c0dc00025c6b2800801c06030677
  | 7, 6, 7 => 0x10080180c24851001c0424c0d0180c174007010080375a0180c001cb6010080340c0dca171ac0425c460180f19dc58010080340c0dc6770100803406030670d5c6b0201e0340c0dc6770100d0180c174eb001c040200d0180c0009470100d0180c17400025c040200d0180c1700070100803406031ae001c040201c0180c144007000080180c1448c0018040200d0180c07c007
  | 7, 6, 8 => 0x2d804034060305d285c6b010080340c2cc677010080340603000d71c6b0c00d00c060306770201c034060308c001c580100d0180c1746771ac1e034060305d19dccb0200d0180c2300077e8040200d0180c001c6b010ae00c0603067701008035500180c001c040d00d0180c19c007010080340603021001c040235b034060300071f8040980d0180c001c040200d0bc0c0003a7
  | 7, 6, 9 => 0x1ac040f8060305d19dc6b0100d018923046771ac0403406030c019df5f0100803406030007010cc0200d01827001c0803406030922300070121a0200603051001c040200d0180c3c8007d78040200d0180c001c6b010082e806030677010088c40d01827001c6b010b92e00603067701008034da0180c251c66010080343203000701008034b703040001c040200d01b5d030677
  | 7, 6, 10 => 0x100d0303717467001c6b0101c03406340677360080340603067001c6b0100d018ce3346771ac04034060a80c19dc04020da0180c1440071ac040340609c5d19dc6b010cb00c0609c67700004020330180c00186b010080180c328677000043300d0180c0e986b01034034320306771ac040200d3100c19dc0028008034060300061ac040200d018c319dc040236003406030677
  | 7, 6, 11 => 0x1ac04020d60180c19dc6b020070180c0846771ac7e098070180c19dc58010cc0200d0180c7000040200d018d00018040200d9f806030007160040223103406031c6b0200609c51230677198040200d0180c001c6bd84040200d0180c71ac300200d0303719dc040200d0180c7e400701008034062dc0c001c04020070180c144007010080340608467001c040200d0180c1d0007
  | 7, 6, 12 => 0x10080340603000d89c040200d368062dc0c7010cb0200d0080c001d380100803406030007010086fc0d0180c001c08034070180c2300071ac040d00d0180c19dc04021a0034060300071ac04020d70180c19dc6b0c00d0180c174677010080180c14467001c040200d0180f09c007198040200d0180c095c6b32c3000c060306770200d368060308c001c040a00d0180c19c007
  | 7, 6, 13 => 0x1ac0439c0d0180c19dc040200d0180c4400070100825c0d0180f001d1e010080180c144007010080340609da5001c7e1980803406030007
  | 8, 0, 0 => 0x1ac040200da4c060306781ac08034068300c2306781ac040222503406030008010080700d0180c19c0081ac040207d034060306781ac040200d0180c9086780000489c08034060300071ac040200d0180ca406781ac040200d0180c3346781ac04020060302714467800008034060308c19c0071ad6e0100803406030678010cb0200d0180c19c0081ac041bc080340609c6781ac040340603051174678001020100803406030677
  | 8, 0, 1 => 0x6b36008034060306771ac0803406030272306781ac040200d0180c000dc80006b01008034060323771ac040200da64060306781ac0402068034060306781ac040200d0180c3486781ac04020970180c14467801008034060309219c0081ac040200d2e006030678910040200d0180c2846781ac040200d0180c19ce081ac0470408034060306781ac040200d0180ca506788a46b010080340609c678010080340603067000dc8
  | 8, 0, 2 => 0x1ae6b0100803406030678000b61ac040200d01827701008034060305d2846781ac04022a1034060306781ac040200da800603067819a3401008034060306781ac040200da7c06030678002ba01008034060300071ac040200d0180ca786781ac04021e2034060306781ac66010080340609c6781ac040200da70060306780006b01008034068f4dc71ac040200da6c060306780006b01008034060846770006b0100d03037174677
  | 8, 0, 3 => 0x1ac08034060308c82c6781ac040222503406030678940040200d8a0060306781ac040200d019d00306781ac040200da98060306782d86b01008034060302c81ac04a9408034060306780006b010080180c1446771ac7e01008034060306a8000040200d0180c0003a71ac08034060308ca88678000040200d0180c908a17950040200d0180c284678000040200d0180c0007371ac040200d0190a0306781ac0825c0d0180c230678
  | 8, 0, 4 => 0x1ac0425c46034060306781ac041bc080340c0dc6781ac040201c034060306781ac0489c080340609c6780006b0200d0180c2306771ac04020060305119e2481aeae01008034060306781ac0432c08034060306781ac04036810180c17467801008034070180c19c0089100402068034060306781ac040200d0180caac678010e90200d0180c284678aa46b01008034060306781ac040200d01a3d09c67801008034da0180c19c008
  | 8, 0, 5 => 0x1ac040200d0180c0886781ac040200dd8c060306782d86b01008034060305181ac040200d0180c2486781ac040200d0180c19ca581ac040200d0180cad06780006b010e10340603067701008036280180c2846782da581ac040200d0180c89e0041bc08034060306781ac040200d0180cac46780106f0200d0180c4646781ac04022b0034060306781ac040200d0180c19cdc81ac04020068f40c2686781ac0424c080180c144678
  | 8, 0, 6 => 0x6b01046034060306779506b0100803406030e081ac040200d0182c03c6781ac040200d0180c19c0081ac084bc0d0180c230678478040200d0180c19c0081ac0402115034060306781ac040200d0180cd906788a46b0100d0180c1746781ac040200d8b4063486781ac930200d0180c2306789500402068034060306781ac08034060308c19e2481ac040200d0180c19c6d8000040200d0180c4306771ac041bc0d0180c174678
  | 8, 0, 7 => 0xaf46b010080180c144678010080362d0180c19c00801008034030180c19c0080025001008034060300071ac0489c0d0180c19c8281ac040200d0180c84c678000b61ac040200d0303771ac040200d0182719e4981ac04021e0034060306781ac66010080340c0dc6781ac0486808034060306781ac040200d4f8060306781aeba010080340609c6781ac040200d0180cae46781ac040200d0180c19f6581f8040200d0180c284678
  | 8, 0, 8 => 0x10081a00d8a0060306781ac040200d0180c1ce2481ac040200d8f40c2f8678b106b01008034060306780006b01008034060328979fc6b0100803406030678000b61ac04034060305d7000040200d0180c2300070100803406030670008281ac040200d368060306781ac0432c08034060046781ac040200d01abf0306781ac660100d0180c1746781ac6f0200d0180c0b06781ac0402345034060306781ac040200d0180caf8678
  | 8, 0, 9 => 0x1ac04034068f40c1746782d86bd98040200d0180c8910040200d0180c19c0080100803406030272846781ac0489c080340c0dc6781ac040200d0180c0008289e06b010080180c1446781ac0402006031191446781ac040200d0180cb1c678000040200d0180c2840071ac040200db18060306781ac040200d01c060306781ac040200d8f40c0dc6780006b01008034060306a71ac04034068f40c3086781ac040200d8b406030008
  | 8, 0, 10 => 0x100803406030a1d9c678b386b01008034060306789e06b0200d0180c2306781ac0803406031192306789106b01008034060300081adaf0200d0180c2306781ac040200d0180c0046781ac7e0200d01c060306780100825c0d0180c2846781ac0489c0d0180c1746781ac040200db30060306781ac04022cb034060306781ac660200d0180c0b06780006b0200d0190a0306772d86b01008036810180c81adb40100803406030678
  | 8, 0, 11 => 0x1ac040200d00c060306781ac04022310180c1446781ac041a01c034060306781ac040221f0340609c6780006b01070034060306771ac0432c6803406030678950040200d0180c19c0082d86b0106f0200d0180c801008034060305d19c0081ac04b4c08034060306781aed201008034060306781ac040200d0180c19ed18da0b61ac040200d0180c81ac040200d0180cb406781aecf01008034060306781ad1e0100803406030678
  | 8, 0, 12 => 0x1ac040200d018272306781ac043a40803406030a58010e90200d0180c19c0081ac04b7008034060306781ac040200d0180c73c6781ac041a00d0180c2486781aeba0100d0180c1746781ac04022db03406030678000040206803406030007002781bc08034060306779506b0100803406030008000040200d0180c2846771ac66010080cc060306789106b1a408034060306789406b010080340609c6782da291ac040200d0180c8
  | 8, 0, 13 => 0x9106b01008034060306781ac040200d0180c19ee280100803406030a119e2480026b010080340603000701008036280180c19c0082d86b010080367e0180c81ac040200d0180cb806781ac040200d0180cb7c6782d86b198040200d0180c81ac040200d018272846789406b010088a0060306781ac088c40d0180c230678a38b61ac040200d0180c80100833c0d0180c19c0082d86b013690200d0180c80006b0100825c0603c677
  | 8, 0, 14 => 0x1ac0432c0800c060306781f8040200d0180c19c0081ac040200d0180c8646781ac040200d0180c13c6781aeef01008034060306781ac04bb408034060306781ac040200d0180c19eec81ac04020060300f1446781ac040200d8a0060300081ac040200d0180c3086781ac04ba808034060306782d86b010080180c14467800000010080180c1440061ac040200d0180c6f4678010930200d0180c2846781ac040200d0180cda8678
  | 8, 0, 15 => 0x1ac08034060300f2306781ac040200dbd4060306781ac04bd00803406030678000040200d0180c000dc71ac041a408034060306781ac040200d0180ca346781ac040700d0180c2486781ac040200dbcc060306782d86b0200d0180c230678000040201c034060300070006b01008034060324279506b0100803406030678000000200d0180c2300060000432c08034060300071ac040200d0f8060306781ac040200d0180c174678
  | 8, 1, 0 => 0x1ac04020cf034060306781ac040200d0180c98c6781ac040200d030372306781ac040200d0180c19c9e81ac04020680340609c6781ac040200dc0006030678bf46b010080340603067800004021e2034060306771ac040200dbf006030678000040200d0180c2480079406b010080340c0dc6781ac040200d0180cbec6781ac08034068f40c4386781ac04022fa0180c1446781ac040200d0180cad4678bdc6b0100803406030678
  | 8, 1, 1 => 0x9e0040200d0180c2846781ac04034060305d230678010080340603119284678c106b01008034060306782d86b01008034060307381ae6b010080340609c6781ac040200d030372846781ac040200d8a00603067801008034060302719c0082d86bae8040200d0180c8c086b01008034060306781ac042b808034060306781ac040230103406030678010088940d8b8060306781ac040200d75c060306789406b0100d0180c174678
  | 8, 1, 2 => 0x6b0200d018272306771ac0432c080340609c678c386b0100803406030678160040200d0180c19c0081ac040200d0180c4dc678000040200d01c060300070006b01008034063486771ac7e01008034060306781ac08034060308c4b8678000040200d368060300071ac0402309034060306781ac04020060302c1446781ac04034060305d2846780100825c0d0180c19c0081ac040200dc14060306780006b0100801827144677
  | 8, 1, 3 => 0x1ac04034060305d3346781ac040200d01a0c0306781ac6601008034060b06781ad1e0101c034060306781ac040200d0189209c6789606b010080180c1446781ac040368c0180c174678010088c40d0180c2846780006b0100803406030a57000040200d0180c19c0071ac08037130180c2306781ac0402312034060306781ac08034060302c2306781ac040200d0182719cdc8c3c6b01008034060306781ac040201c0340609c678
  | 8, 1, 4 => 0x1ae6b010080340c0dc678010930200d0180c19c0081ac041a00d0180c1746789606b0200d0180c2306781ac040200d0180c09c6781ac040700d00c060306780100803406030670000981ac040200d0182719c0081ac0432c0d00c06030678010cb26408034060306780011e01008034060300071ac040200d0180c890dc81ac040200d0180c10c6781accb0c008034060306781ac04020680340c0dc6780006b01008034060306d7
  | 8, 1, 5 => 0x1ac040200d0180cc706788a4041bc08034060306782d8040200d0180c2846781ac040200d0180ca886781ac04034060305da786781acea01008034060306780006b1a408034060306771ac0402097034060306780006b01008030371446772da501ac040200d0180c81ac04034030180c248678000040200d8b4060300071ac0803406030512306781ac040202603406030678000040200d00c060300070006b0122703406030827
  | 8, 1, 6 => 0x1ac040201c0340c0dc6780006b0200d030372306771ac0432c080340c0dc6781ac040200d8b8060306781ac040200dc84060306781ac040200d0180c82c678c806b01008034060306781606b01008034060306780006b01006030511746771ac040200d01c0609c6781ac040231f0340603067801008034060300f2846781ac04c7808034060306782d86b01008034060308c81ae6b0100d0180c17467828c6b0100803406030678
  | 8, 1, 7 => 0x1ac04022810180c1446781ac040200d0180cca06781ac040700d0180c1746781ac040200d019180306780006b034060305d2306771ac040200d030920dc6781ac0432c0d0180c1746781acec01008034060306781ac0424c08034062486781ac040222d0187c0306781ac040200d0180cc906781ae6201008034060306781ac6601034034060306780006b010082e0060306771ac040200d0303719cdc81ac040200d0180cd24678
  | 8, 1, 8 => 0x1af2c01008034060306781ac0424c08034060306781ac08034060308c6b86780025401008034060300071ac040200d0303719c0081ac04020060305119f2b81ac040340603092174678000040200d0180c1740071ac040200d0180c3ac6781ac040200d0180c19c0981adfa010080180c1446781ac040200d0cc060306781ad1e010080340609c6781ac04034060305d19cdc81ac040200d0180c8086789106b0100803406032aa8
  | 8, 1, 9 => 0x250010088a0060306771ac04034060305d19c0081ac044540d0180c1746781ac040200d0180ccb86789e06b01008034060306d81ac040200d0180cae06781ac040232d034060306781ac08036810180c2306781ac0425808034060306781ac043a41c034060306781ac7e0100801c060306781ac040200d00c0609c6781ac040212f034060306781ac0432ce9034060306781ac041bc080180c1446789e0040200d0180c19c008
  | 8, 1, 10 => 0x6b01008034060046771ac040200d8b4060322481ac04cc808034060306781ac6f0200d0180c23067800004020cf034060300070006b19808034060b06770006b4781c034060306771ac0426408034060306781ac046980803406030678cc06b01008034060306781ac043a40d0180c248678000043a408034060300079e06b01008034060300081ac04020fa034060306782d86b010081a00d0180c88a46b010080180c144678
  | 8, 1, 11 => 0x1ac0403406032c71746781ac040200d0180c19ce388a46b010e1034060306781ac04034070180c174678010cc0200d0180c19c008000b61ac04020060305171ac04cd80803406030678af46b0100803406030678010088c40d0180c19c0081ad4601008034060306781ac66010080180c1446789e06b0106e034060306781ac0402006030517e46788a46b0200d0180c230678000040200d8a0060300071ac040200d01c0c0dc678
  | 8, 1, 12 => 0x1ac040201e034060306781ac046bc0803406030678000b61ac08034060308c72d86b010cb0200d0180c81ac04020068f40c1446780006b010084f806030677dacb61ac040200d0180c81ac040200dce4060306781ac040200d018271746781ad1e010080340c0dc6781ad1e0100803406030e381ac660200d0180c2306780007e01008034060300071ac040200d018f10306781ac040200d0180c7b06782d86b010088940d0180c8
  | 8, 1, 13 => 0x1ac08034068f40c2306781ac043a4080340609c6780136d0200d0180c2846782d86b01008034060309282d8040200d0180c19c0081ac08034070180c0b06781ac040200d00c0c0dc6781ac040236c034060306781ad1e0100d0180c1746781ac040200dcec060306781ac040200d01ab509c6781ac0489c080180c144678010080362d018f10306781ac043a4080f8060306782d86b010080700d0180c81ac040200d0180c304678
  | 8, 1, 14 => 0xd046b01008034060306781ac0433008034060306781ac040200dc140609c6781aeba010080180c1446781ac040200d0180c4506781ac040200d8a00609c6781ac0402194034060306781ac040200d0180c3406781ac040200d0180ccf4678000040200d0180c09c0071ae270200d0180c2306782d86b01008034060300081ac04034030180c1746781ac0402034034060306780006b01008034060309e701008034060300f19c008
  | 8, 1, 15 => 0x1ac040236e034060306781ac040200d030371746781ac040200d0189203c6781ad9701008034060306781ac040200d0180cd106781ac042a808034060306781aeba0200d0180c2306782d86b01008034070180c80005801008034060300071ac7e010080340609c6781ac040c008034060306789fcb61ac040200d0180c81af4201008034060306780006b1f80801c060306772d86b01008d140d0180c8000040209703406030007
  | 8, 2, 0 => 0x2d86b478040200d0180c81ac040200ddc006030678930b601008034060306788a4040200d0180c2846781ac040200d0180c03c67801008034060302c19c0081ac0825c1e03406030678dbc6b01008034060306782d86b01008034060306781ac040200d0180cd1c678000040200d0182719c0070000001008034060300061ac040200d0180c5446781ac6f0201c03406030678950040200d0180c4646781aeb60100803406030678
  | 8, 2, 1 => 0x1ac040200d0180c19e468960040200d0180c19c0080005801008034060306770006b0201e034060306771ac040200dbe8060306782d86b01008034030180c81ac660201c03406030678930b61ac040200d0180c8dc46b01008034060306781ac040200d8a00c0dc6781ac0424c0d0180c2486781ac043a40d0180c1746780000424c08034060300071ac040200d0180c6946781ac040200d018ce030678000040200d0180c000097
  | 8, 2, 2 => 0x1008034068f40c2846781ac040200d0180c4b86781ac04d3408034060306789506b01008034064646781ac0402006030512306781ac7e010080340c0dc6780106f02068034060306780006b010080f80603067701008034060305119c0082d86b01008034060308281ac04036280180c1746789406b010080180c144678000b60100803406030a171ac040200d0180c8786781ac04020970340609c678010080340603067000178
  | 8, 2, 3 => 0x1ac040200d030270dc6781ac0424c080340609c67800004020fa034060306770006b0c0080340603067700004034060305d19c0071ac040200dc4c060306781ac040200d0180c0b06781af4f01008034060306781ae6b0200d0180c19c738000040200d0303719c0071ac7e0100d0180c1746780006b010080340609c6771ac0402046034060306782da441ac040200d0180c80100825cfa034060306789406b0200d0180c230678
  | 8, 2, 4 => 0x1ac040200d0180cdc86781ac04020680180c1446781ac04698080340609c67801008036810180c19c0081ac040200d0180c1446781ac043a408034063406781ac04020970340c0dc6781ac0403406030271746781ac0402353034060306780100803406030670009481ac040200d0180c19c1789606b01008034060306780006b2a80803406030677a006b0200d0180c2306780000426408034060306771aca00100803406030678
  | 8, 2, 5 => 0x1ac040200d0180c9c86780006b010cb00c060306771ac04020067400c1446781ac041bc08034060300081ac040200d0180c5146780006b0100d0180c3086771ac081a00d0180c2306781ac0402070034060306780000433008034060300070106f0200d0180c19c0081ad46010080340609c6780000402231034060300071ac04020070180c03c6781ac0425c0d0180c1746781ac040200d0180cd586781ac040200ddcc06030678
  | 8, 2, 6 => 0x1ac040200dd6806030678000040200d0180c03c0071ac04034060305d3ac6781ac040200d0180c19c9481ac040200d0180c1706781ac040200d0180c6b86781ac040201c0180c144678198040200d0180c19c0080006b02006030512306771ac0432c080180c1446781ac0424c080340c0dc67801008034062dc0c19c0081acec0100d0180c1746781ac040200d0180cd5c6781af7401008034060306780006b0100d0180c174677
  | 8, 2, 7 => 0x1ac04868080180c1446781af5e01008034060306781ac04022310340609c6781ac041bc08034060306781ac6601008034320306781ac04020060305119c008da06b01008034060306781ac080700d0180c2306781accb0200d0180c2306784e0040200d0180c19c0081adfa01008034060306781ac040200d540060306781ac040200d0180c0846781ac7e01026034060306781ac0402006030921446781ac0424c0d0180c174678
  | 8, 2, 8 => 0x100803406030670003a80006b010080340634067700000010080340609c0061ac040200d9f806030678ae8040200d0180c19c0081ac6601008034060306781ac040200d0180c7e46781ac040200d018b70306781ac04020070180c1446781ac7e1bc08034060306781ac040200ddd4060306781ac08034060308c19c0080006b010080cc060306770006b2800803406030677d7c6b01008034060306781ac080340603092230678
  | 8, 2, 9 => 0x8a46b49408034060306781ac040200d0180c6686781ac04022280180c03c6781ac7e01008034450306780006b01026034060306771ac04020970340603c6781ad1e010080180c1446781ac040200d018276946781ac7e1980803406030678000040200d0180c19e4671ac0432c08034020306781ad3801008034060306781ac04021bf034060306781ac08034070180c2306781ac040200d0180f09c678000040200d0180c0b0007
  | 8, 2, 10 => 0x1ac08034030180c2306781ac048e808034060306781ac04020060305173c6781ac04020970341d0306781ac048c40d0180c1746781ad1e0200d0180c2306781ac040200d0180c8c06781ac04034060305d450678000040200d0180c1440078a65401008034060306789ac040200d0180c2846781ac04020030180c1446781ac040200d01827878678000040200d0180c00017700258010080340603000700000160040200d0180c6
  | 8, 2, 11 => 0x1ae5301008034060306781ac04034060300f1746781ac0402006030511746789406b01008034060300081ac04020060305186467801008034060308c19c0081ac040224f03406030678000000100d0180c1740061ac040200d0300f0dc6781ac040200d0180c92c6780100803406030a119cdc81ac040200d0182c09c6781ac040200d0180c19c3a80006b010930340624867700000010080340c0dc0061ac040200d0180c7f4678
  | 8, 2, 12 => 0x6b01008034270dc6771ac040221f034060306781ac0454808034060306781ac080700d01c060306781ac043a4080180c1446781ac08034060305d2306781ac04020970180c03c678000040200da04060300071ac040200d018271446781ac0436008034060306781ac0467008034060306781ac0496808034060306781ac04034063380c174678000040200d0180c0009479606b010080340609c6781ace93600803406030678
  | 8, 2, 13 => 0x9606b010080340c0dc6781ac040227d034060306781ac040200d0180c9f0678000660100803406030007000040200d018b70300071ac04034060302c1746781ad1e0201c034060306781ac7e010080180c1446781ac040200d0180c2306780006b0100d018271746771aca00200d0180c03c6781ac040200d0302c0dc6781ac040200d018275146781ace90200d0180c2306781ac04021e3034060306781ac7e0100803406084678
  | 8, 2, 14 => 0x1ac040200da30060306789606b0100d0180c174678a146b01008034060306780013801008034060300071ac040200d030371446780006b01034034060306771ac7e0200d0180c2306781ac040200da040609c67800004020060305119c007
  | 9, 0, 0 => 0x9106b0100803406030678000040200d0180c2846771ac040200d8b4060306781ac040200d00c060306781ad1e01008034060306781ac040200d01c060306781ac040200d0180c19c0081ac040200d0180c2486781ac040200d0180c19cdc81ac040201c034060306780006b0200d0180c2306771ac0432c08034060306781ac0402225034060306780006b010080180c1446771ae6b01008034060306781ac040206803406030678
  | 9, 0, 1 => 0x1ac040200d0180c0b06780006b010080340609c6771ac040200d0180c03c6782d86b01008034060306780000001008034060300061ac0402231034060306781ac0424c08034060306780006b01008034060306771ac0402097034060306781ac040200d0180c09c678000040200d0180c19c0071ac7e01008034060306781ac040200d8a0060306781ac043a408034060306789506b01008034060306781ac040200d0180c174678
  | 9, 0, 2 => 0x1ac040200d0180c2306781aeba01008034060306781ac6601008034060306781ac041bc08034060306781ac040200da04060306780006b0100d0180c1746770006b010080340c0dc6771ac040200d0180c1446789606b0100803406030678
  | 10, 0, 0 => 0x6b0100803406030677
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 54
  | 6 => 64
  | 7 => 74
  | 8 => 84
  | 9 => 84
  | 10 => 74
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xaf6a087c7403e3a019a0317b337abfbfd5fdfffffa32a08444002220000003ffeaa1fff10fff887f90aa0f527c03a3e01d181a317b337abfbfd5fdfffff5cd5f7bbbffdddfffffffffffff55040aa8200000
  | 0, 1 => 0xc4557b837bdc1bdf9bbc00155eaaf50557a87f90af6f5ffc77bfe3bdf9bbd7357deeefff777fffffffffaa87ffc43ffe21fe42bdbd7ff1deff8ef7e6ef5cd5f7910100880800003ea7fc9fe2f8ff17c7978
  | 0, 2 => 0xfffaa8554002aa0000003ffffff55040aa82000005cd5f7910100880800003ea6a97fe217ff10bf917ffffffffffffffffffffd4257de0e2ff0717f997fffffffd54102aa0800003ffeaa1fff10fff887f90
  | 0, 3 => 0xfa9ff27f8be3fc5f1e5e3ffeaa1fff10fff887f90c5eccdeafeff57f7fffffea6a81fe210ff1087910fffffa554102aa0800002bdbd7ff1deff8ef7e6ef5cd5f7bbbffdddfffffffea7fc9fe250ff1287910
  | 0, 4 => 0xa32a08444002220000003ea7fc9fe2f8ff17c7978ffffffd54102aa0800003ffffffffffffffffffff000005aabefd55f7fffffceeaa11f2108f90819105cd5f7bbbffdddfffffffffffff55040aa8200000
  | 0, 5 => 0xfffffffffffffffffffffffeaa1fff10fff887f905cd0a03bbc41dde21fe41734280eef10777887f905090a00388401c4206443ea7fc9fe2f8ff17c7978fffffa554102aa0800003ea7fc9fe250ff1287910
  | 0, 6 => 0x3a1332150100a80800002bdbd7ff1deff8ef7e6efffffffd54102aa0800003ea7fc9fe2f8ff17c7978af6f5ffc77bfe3bdf9bbf17b337abfbfd5fdfffff000557aabffd55fffffffffeaa1fff10fff887f90
  | 0, 7 => 0x5600d8076bc03b5e1bbebdbd7ff1deff8ef7e6effa9ff27f8943fc4a1e44157c2b60ff1707f8b9f97fffaa87fc843fe421e443ea7fc954040aa0200000fa9ff27f8be3fc5f1e5e317b337abfbfd5fdfffff
  | 0, 8 => 0xa64a05c4341e21a0e1a1fea7fc9fe2f8ff17c7978c5eccdeafeff57f7fffffffffff55040aa8200000a32f5fc443be221de01bc00155e00def006f786ef5cd5f7bbbffdddfffffff17b337abfbfd5fdfffff
  | 0, 9 => 0x5095f7838bfc1c5fe65fea83d49f00e8f80746068af6f5ffc77bfe3bdf9bbfffeaa1fff10fff887f90fffaa87fc843fe421e440158036ab2b85595c797859b5fa3bcbe1de5f1e5e031155ee0def706f7e6ef
  | 0, 10 => 0x5090a02936bd49b5f9bbfffeaa1fff10fff887f90fa9ff27f8943fc4a1e4417357deeefff777fffffffffaa85542beaa15e01bebdbd7f5b250ad92819105090a00388401c4206443ffffffffffffffffffff
  | 0, 11 => 0x5578003bc001de01be8cbd7f110ef88877806f05600d80741c03a0e1a1c15957e01def00ef786efaf6a087c7403e3a019a03ea7fc954d47aa6a38687fffffa554102aa0800000000000aafbf557dfffff
  | 0, 12 => 0xfffffffffffeaa0800003ffffffffffffffffffff05655a0077a003bd01ba0158036abfbf55fdfffffa32a086efeff77f7fffffffffe955040aa8200000fffaa87fc843fe421e443ceeaa11f2108f9081910
  | 0, 13 => 0xfffaa8554003ffe200003ea7fc9fe250ff17c7910fffffffffd42aa08000039fbb37bbfbfddfdfffffffffffd54103ffffe0003fffffffffffaa8200000fffaa87fc843ffe21e443ea7fc954040ff17c0000
  | 0, 14 => 0xaf6f5ffc77bfe3bdf9bbce84cc8540402a02000005cd5f7bbbffdddffffffc000000aafbf557dffffffffaa87ffc42aa0000003ea7fc9fe250ff17c7910d5fcedebfeff5ff7fffffea7fc9fe2f8ff1287910
  | 0, 15 => 0xfa9ff27f8be3fc5f1e5e3ffffffffffffffffffffffffffffffffffffffffebdbd7ff1deff8ef7e6effffffa7fffe3ffea1fe4215b137abfbfd5fdffffffffaa87ffc43ffe21fe4015803601d0700e838687
  | 1, 0 => 0x2abefd55f7ffffc15803601d0000e838680ffffffd54102aa080000317b337abfbfd5fdfffffc5eccdeafeff57f7fffffea7fc9fe2f8aa0200000c5eccdeafeff57f7fffffea7fc9fe2f8ff17c7978
  | 1, 1 => 0xfffaa857c842be4206441179336abfbf55fdfffffa32a0844400222000000000155e000ef00077806f0000000002bc0015e01bebdbd7ff1deff8ef7e6effa9ff27f8be3fc5f1e443ffeaa1fff10af9081910
  | 1, 2 => 0xffffffffffffffffffffffb7fdffefffff7fffffffa9ff27f8be3fc5f1e5e2bdbd7f51040a88200000fedff7ffbffffdffffffd6257c8ee2f87717c7978000005aabefc0000fffffffffff55d47aa8200000
  | 1, 3 => 0xfffaa87ffc43ffe21fe43fffffffffffaa8200000af6f5ffc77bfe3bdf9bbc00155e000ef006f786efa32a08444002220000002bdbd7ff1deff8ef7e6efffffffd54103ffffe0003ffeaa1fff10fff887f90
  | 1, 4 => 0x2abefd55f7fffffea7fc9fe2f8ff17c7978fffffffffffeaa08000000000000a21005108191005600d80741d57f7fffffffeaa1fff10ff90879100000002abefc00001ffffffffffffffffffffffff
  | 1, 5 => 0x5cd5f7bbbffdddfffffffffffffffffffffffffffa32a084440022200000014242800e2100710819105cd5f7b937bdc9bdf9bbfffeaa1fff10fff887f90fffffffffd43ffffffe4000155e000ef00077806f
  | 1, 6 => 0xffffffffffffffffffffc00000000000557dffffffa9ff27f8943fc5f1e44000155e000ef00077806f3a1332150100a808000014242800e210071081910fa9ff255351ffc5f01a1fffeaa1fff10fff887f90
  | 1, 7 => 0xffffffd54102aa080000317b337abfbfd5fdffffffa9ff2578943fc5f06443ffeaa1fff10fff887f90fffaa87fc843ffe21e442bdbd7ff1deff8ef7e6effa9ff27f8be3fc5f1e5e2bdbd7ff1deff8ef7e6ef
  | 1, 8 => 0xaf6f5ffc77bfe3bdf9bbfea7fc9fe2f8ff17c7978ffffffd54102aa080000317b337abfbfd5fdfffff5cd5f7bbbffdddfffffffea7fc9fe2f8ff17c797801200800400002000000015803601d0700e838687
  | 1, 9 => 0xfffffffd77bfebbdf9bbd77d7feeffff77fffffff04400580341c01a0e1a1fffffffff2f8ff97c7978ffffffffffffffffffffd4242800e2100710819100005578003bc001de01bebdbd7ff1deff8ef7e6ef
  | 1, 10 => 0xaf6f5ffc77bfe3bdf9bbfffffffffffffffffffffaf6f5ffc77bfe3bdf9bbfffffe9ff2f8ffffc7978fffffffffffeaa08000017357deeefff777fffffffffffffffd43ffea1fe417357deeefff777ffffff
  | 1, 11 => 0xfffaa87ffc43ffe21fe417357deeefff777ffffffffffffd54102aa08000017357deeefff220200000ffffffd54102aa0800003ffffffffffffffffffffaf6f5ffc77bfe3bdf9bbfffeaa1fff10fff887f90
  | 1, 12 => 0xfa9ff27f8be3fc5f1e5e377f7ffefffff7fffffff05600d80741c03a0e1a1fffffff55040fffff8000fffffa7fffe2aa0800003ffffff55040aa8200000fa9ff27f8be3fc5f1e5e3fffffffffffaa8200000
  | 1, 13 => 0xffffffd54102aa080000317b337abfbfd5fdffffffffffffd77bfebbdf9bbfffeab7fff17fff8bff9705600800740003a001a03ffffffffffffffffffffffffffffffffffffffffd7357deeefff777ffffff
  | 1, 14 => 0xfffffffffffeaa0800003ffeaa1fff10fff887f90c5eccdeafeff57f7fffffffeaa1fff10fffdffffffffaa87ffefffff7fffffffffffff2f8ff97c7978ffffffd54103ffffe00014242800e210071081910
  | 1, 15 => 0x5090a02936bc1c4219bbe8ca82111000888000000fffaa87ffc42aa15e01bfea7fc9fe2f8ff17c79780005578003bc001de01bfffffff55040fffff8000ffffffd54102aa0800003bfbf7ffbffffdfffffff
  | 2, 0 => 0xc5eccdeafeff57f7ffffffffffff5deffaef7e6efc5eccdeafeff57f7ffffd4242800e210071081910fa9ff2578942bc4a06443ffffe955040ffffc0000af6f5ffc77bfe3bdf9bbc00155e000ef00077806f
  | 2, 1 => 0x5600d80741c03a0e1a1fffeaa1fff10fff887f90c5eccdeafeff57f7fffffffffff55040fffff80000000002abee155f71ffe3ffeaa1fff10fff887f90ffffffd54103ffffe0000000000aafbf557dfffff
  | 2, 2 => 0x5600d80741c03b5e1bbfffeaa1fff10fff887f90af6f5ffc77bfe3bdf9bbc15803601d0700e838687ffffffd5411eaa0800003ffffffffffffffffffff5cd5f7bbbffdddffffffc00000000d07006838687
  | 2, 3 => 0xffffffd54102aa0800003ffffe9ffff8ffffc7ff8fffaa87ffc43fe421e443ea7fc9fe2f8ff17c7978fa9ff27f8be3fc5f1e5e3ea7fc9fe2f8ff17c79785cd5f7910101ddffe0003ea7fc9fe2f8ff17c7978
  | 2, 4 => 0xfa9ff27f8be3fc5f1e5e3ffeaa1fff17fff887f97fffaa87ffc43ffe21fe428ca82111000888000000fbbffa554102aa080000015803601d0700e838687fffaa87ffc43ffe21fe43ffeaa1fff17fff8bff97
  | 2, 5 => 0xaf6f5ffc77bfe3bdf9bbc00155e000ef00077806f5cd5f7bbbffdddfffffff17b337abfbfd5fdfffffaf6f5ffc77bfe3bdf9bbc15803601d075595c7978af6f5fd6c943e3bde64417357deeefff777ffffff
  | 2, 6 => 0x3ea7fc9fe2f8ff1287910ffffffd54102aa080000015803601d0700e838687af6f5ffc77bfe3bdf9bbffffffff5deffaef7e6effffaa87ffc43ffe21fe4317b337abfbfd5fdfffff
  | 2, 7 => 0xaf6f5ffc77bfe3bdf9bbebdbd7ff1deff8ef7e6effffaa87ffc43ffe21fe43ffffffffffffffffffff0005578003a0001de01a3ceeaa11f2108f90819105cd5f7bbbd41ddea1fe43fffffffff50fffa87f90
  | 2, 8 => 0xfa9ff27f8be3fc5f1e5e3ffeaa1fff10fff887f90a32a08444002220000003ffffff55040aa8200000fffaa87ffc43ffe21fe4317b337abfbfd5fdfffffa32a08444002220000000e84cc8540402a0200000
  | 2, 9 => 0xaf6f5ffc77bfe3bdf9bbd7357de44040777ff8000fffffffffd43ffea1fe4317b337abfbfd5fdfffff5090a00388401c4206443ea7fc9fe2f8ff17c79780000002abefd55f7e000317b337abfbfd5fdfffff
  | 2, 10 => 0xc5eccdeafeff57f7ffffc15803601d0700e8386870005578003bc001de01bd7357deeefff777ffffff5090a02bbefd5df7fffffffffe9ffff8ffffc7ff8000000000000000000002b93d5ff0deff86f7e6ef
  | 2, 11 => 0xc5eccdeafeff57f7ffffc15803601d0700e83868705600d80741c03a0e1a1fea7fc9fe2f8ff17c7978fa9ff27f8bfffc5ffe5fc00000000000000000000fa9ff27f8943fc5f1e440000000aafbf557dfffff
  | 2, 12 => 0xffffffffc943fe4a1e443ea7fc9fefffff7ffffffc5eccdeafeff57f7fffffffeaa1fff10fff887f90fffaa87ffc43ffe21fe43ea7fc9fe2ffff17c797fffffffd54102aa0800003ffffff55040aa8200000
  | 2, 13 => 0xc5eccdeafeff57f7fffffffffe9ffff8ffffc7ff85cd5f7bbbffdddfffffffffffe955040ff97c0000000557aabd40001dffe42bdbd7ff1deff8ef7e6efc5eccdeafeff57f7fffffffffff55040aa8200000
  | 2, 14 => 0xfa9ff27f8be3fc5f1e5e3ffffff55040aa8200000a32a086efeff77f7ffffebdbd7ff1deff8ef7e6effffffffffffffffffffffffeaa1fff10fff887f90ffffffd543beaa1de01bc00155e00040000200000
  | 2, 15 => 0x2abefd55f7fffff17b337abfbfd5fdffffffa9ff27f8be3fc5f1e5e015803601d0000e8006800005578003bc001de01bfea7fc9fe2f8ff17c7978fa9ff27f8be3fc5f1e5e3ffeaa1fff10fff887f90
  | 3, 0 => 0xfa9ff27f8be3fc5f1e5e3ffffe9ffff8aa8200000fa9ff27f8be3fc5f1e5e3ffffff55d47aaea386870005578003bc001de01bc000000aafbf557dffffffffaa87ffc43ffe21fe4317b337abfbfd5fdfffff
  | 3, 1 => 0x2abefd55f7fffffea7fc9fe2f8ff17c79780005578003bc001de01bd7357deeefff777fffffffffaa87ffc43ffe21fe43ffffff55040aa82000005cd5f7bbbffdddfffffffffeaa1fff10fff887f90
  | 3, 2 => 0xffffffd54103ffffe0003ea7fc9fe2f8ff17c7978ffffffffcbe3fe5f1e5e3ffffffffffffffffffffaf6f5ffc77bfe3bdf9bbfffffff55040aa8200000fffffa7ffd43ffea1fe43ffffe9ffff8aa8200000
  | 3, 3 => 0xa32a08444002220000003ea7fc9fe2f8ff12879105cd5f7bbbffdddffffffffb7fdffefffff7ffffffc5eccdeafeff57f7ffffd57c2b60ff1707f8b9f97fffeedfffefffff7ffffd7357deeefff777ffffff
  | 3, 4 => 0x5600d80741c03a0e1a1feeffe9ff2f8ff97c7978a20a00440002200000002bdbd7ff1deff8ef7e6efffffffd54102aa08000028ca82111000888000000fa9ff27fbffffdffffffc000000aa2b85515c7978
  | 3, 5 => 0xfa9ff7ff8bfffc5ffe5fc001548000e8000740068af6f5ffc77bfe3bdf9bbebdbd7ff1deff8ef7e6effa9ff27f8be3fc5f1e5e3ffeaa1fff10fff887f90c5eccdeafeff57f7ffffe8ca82111000888000000
  | 3, 6 => 0x5600d80741c03a0e1a1c15803601d0700e838687fa9ff27f8be3fc5f1e5e3ffffe9ffff8ffffc7ff8fbbaa87fc843fe421e443ffeaa1fff10fff887910fa9ff27f8be3fc5f1e5e0000000aafbf557dfffff
  | 3, 7 => 0xfffffffffffffffffffffffeab7fff17fff8bff97000000000000000000003fffffff5deffaef7e6efffffffd5751eaba8e1a1c15803601000008000000af6f5ffc77bfe3bdf9bbe8ca821bbfbf888007fff
  | 3, 8 => 0x5578003a0001d001a3ea7fc9fe2f8ff17c79780005578003bc001de01bce84cc8540402a02000000005578003bc001de01bc00000000000000000000fedff7ffbffffdfffffffffeaa1fff10fff887f90
  | 3, 9 => 0x5090a00388401c420644317b337abfbfd5fdfffffc5eccdeafeff57f7fffffffffe9fff50aa8200000ffffffd7c942be4a064414242800400002000000005600daafefd57f7fffffffeaa1fff10fff887f90
  | 3, 10 => 0xaf6f5a7c77a3e3bd19ba17357deeefff777ffffff5cd5f7bbbffdddfffffffea7fc9fe2f8ff17c79785090a00388401c4206443ffffff55040aa82000005cd5f7bbbffdddffffffd7357deeefff777ffffff
  | 3, 11 => 0xfffffffffd43ffea1fe43ffffff55040aa8200000fedff7ffbffffdfffffffea7fc9fe2f8ff17c7978af6f5ffc77bfe3bdf9bbebdbd7ff1deff8ef7e6efffffffd54102aa0800003fffffffff50fffa87f90
  | 3, 12 => 0x5cd5f7bbbffdddfffffffffeaa1fff10fff887f90af6f5ffefffff7ffffffc000000a0daf506d7e6effffffffffffffffffffffffffff55040ff97c000005600d80741c03a0e1a1ffb7fdffefffff7ffffff
  | 3, 13 => 0x5cd5f7bbbffdddffffffd4242800e210071081910fffaa87fc843ffe21e44000155eaafff00077ffffaf6f5ffc77bfe3bdf9bbc000000000000000000005cd5f7bbbffdddfffffff17b337abfbfd5fdfffff
  | 3, 14 => 0xfffffa7fffe2aa080000031155ee0def706f7e6ef3a1332150100a8080000317b337abfbfd5fdfffff3a1332150100a80800003ffffff55040aa8200000fa9ff27f8be3fc5f1e5e14242800e210071081910
  | 3, 15 => 0x5600d80741c03a0e1a1fffeaa1fff10fff887f90a76a0dc4741e23a0e1a1fffeaa1fffbffffdfffff0000002abc4155e21fe43ffeaa1fff10fff887f905090a00388401c4206443ffeaa1fff10fff887f90
  | 4, 0 => 0xfffffa7fffe3ffff1ffe3ffffff55040aa8200000c5eccdeafeff57f7ffffe8ca82111000888000000c5eccdeafeff57f7ffffc000016000070000380070000002abefd55f7ffffd7357deeefff777ffffff
  | 4, 1 => 0xffffffd54102aa0800003ffffe9ff2f8ff97c79780005578003bc001de01bd7357deeefff777ffffff0005578003bc001de01bc15803601daf00e8386effa9ff27fbffffc5f1ffffffffff55040aa8207fff
  | 4, 2 => 0xfffaa87ffc43ffe21fe43ea7fc9fe2f8ff17c79785090a00388401c420644000155e000ef00077806f000000000000000000003ffeaa1fff10fff887f905cd5f7bbbffdddffffffd4242800e210071081910
  | 4, 3 => 0xaf6f5ffc77bfe3bdf9bbe8ca82111000888000000fffaa87ffc43ffe21fe4317b337abfbfd5fdffffffa9ff27f8be3fc5f1e5e3ea7fc9fe2f8ff17c79785090a00388401c4206443ffffff55047aa8238007
  | 4, 4 => 0xfffffffffffffe5f1e5e3ffeaa1fff10fff887f90ffffffffffffebbdf9bbebdbd7ff1defa88200000efefdffefffea208000017357deeefff777ffffffffffffd54102aa0800000000000aafbf557dfffff
  | 4, 5 => 0x5090a00388401c4206443ffffff55040faef78000fffffffffffffffffffffffffffffffffffffffff00000000000155f7fffff77f7ffefffff7fffffffffffffffffffffffffffebdbd7f51040f8ef78000
  | 4, 6 => 0xfffffffd77beaa0800002bdbd7ffbffff8ef7ffff3a1332150100a80800003ffffff55040fffff80005cd0a03bbc40880000003fffffffffffaa8200000efefdffefffff7ffffffd624280ee210771087910
  | 4, 7 => 0xffffffd54103ffffe0003ffffffffffffa8746068fffffffffffffffffffffffffff55040fffff8000ffffffd54102aa0800003fb7fc9feff8ff7fc7ff8ffffffd54103ffffe01bc000000000af557dfffff
  | 4, 8 => 0x5578003bc001de01bc000000aafbf000000000ffffffffcbe3fffffe5e3ffffffff2f8ffffff978ffffffffffffffffffffffffffffffffaa8207ffffffaa87ffc43fe421e443fffffffffffaa8200000
  | 4, 9 => 0xea8fd27e8be3f45f1e5e0000000aafbf000007fff5090a00388415df7fffffffffff55040fffffffffffffffffffffebbdf9bbc000000aafbf000007fffa32a08444002220000003fffffff50e8aa8200000
  | 4, 10 => 0x155f7fffffffeaa1fffbffff887fffaf6f5ffc77bfe3bdf9bbffffffffffffffffffffffffffffd77bffffff9bbffb7fdffe2f8ff17c7978ffffffffffffffffffffffffffff5deffffffe6ef
  | 4, 11 => 0xffffffd54103ebbde0003ffffff55040fffff8000fffffffffffeaa08000028ca82111000ddfdfffffffffffd5751fffffe1a1fffffffffffffffffffffffffffd54103ffffffe43ffffffffffffffff8000
  | 4, 12 => 0xddfdfffbffffdfffffffffffffffffffaa8200000ffffffd54103ffffe000000155e000ef0002000005cd5f7bbbffdddea1fe43fffffffff50fffffff90fffffffffffeaa0800003ffffff55040fffff8000
  | 4, 13 => 0xffffffffffffffffffffc00000000000557dfe6effedff7d50103fdffe00017357deee2f8777fff978ffffffffffffffea1fe42bda821f1d00a88000000fffffffffd42aa0800003ffffff550efaa8200000
  | 4, 14 => 0xffffffffffffffff1ffe17357deeef50777ffff90fa9ff27f8be3fc5f1e5e3ffffff55040ffffc0000fffffffd77bfffffe00028ca821110008880000000005578037bc001de1bbfffeaa1fff10fff887f90
  | 4, 15 => 0xaf6f5ffc77bff7ffffffc00000000000506d7e6effa9ee07f8ae3fc571e5e3ffffffffffffffa87f900000002abefc00001fffc000000aafbf000007fff0000002a8ae000001e5e3fffffffff50fffffff90
  | 5, 0 => 0xfffffffffd42aa0800003ffffffffffffffffffffffffffffffffffffffffebdbd7ff1d40f8ea06680ffffffd54103ffea00003ffffffffffffffa87f90ddfdfffbffffdffffffffffffff550effffff806f
  | 5, 1 => 0x580001d55f7ffffd7357deeefff777ffffff00000000000155f7fffff17b337abfbfd5fdffffffffffffffffebe4a0644173428044000220000000fffffffffffeaa0800003fffffffffffff9287910
  | 5, 2 => 0x1a0e1a1ffffffffffffaa8200000ffffffd54103ffffe000000044800040000200000c5eccdeafeff57f7fffffeeffe9ff2f8aa8200000000000000000000000000201548e00e8700746068
  | 5, 3 => 0xddfdffd14103dfffe00001580360100000e838000fffffffd7503eba819a02bdbd7ff1deff88746068ddfdfffbffffdfffffffffffffffffffff97c7978af6f5ffc77bfe3a819a03ffffff55040fffffffff
  | 5, 4 => 0xffffffd5751fffffe1a1f77f3b7effbff7fdffffffffffffffffffffffffffea7fc9fe2f8ff7fffffffffeedfffefffff7ffffc00155e00040000778000efefdffefffff7ffffffe35b57fe1deff0ef7e6ef
  | 5, 5 => 0xffffffd54103ffffe0003ffffffffffffffffffffffffffd54103ffffe0003eeffe955040ff97c00000000000000000015e01bfffffffff2f8aa8200000fffffffffffffffffffffffffff55040fffa80000
  | 5, 6 => 0xffffffffcbe2aa0800003fffffffff50fffffff90fffffffffffeaa08000000000000a2100000019100000002abefc00001fe43ffffffff2f8aa8200000000000000000000000003fffffff5deffffffe6ef
  | 5, 7 => 0x5cd5f7bbbffdddffffffd42428004000071080000ffffffd7c943ffffe6443fffffffffffaa8200000fedff7ffbffffdffffffffffbb7fffbffffdfffff5895f2110101dc5f00000000000aaf10000007f90
  | 5, 8 => 0xfffffffffffeaba8e1a1ebdb937f1daff8ed7e6effffffffffffeaa081ffffffffffff250ffffff910ffffffd54102aba8e0003fffffffffffaa8200000aa0f52540102a00800003ffffff55040fffff8000
  | 5, 9 => 0xffffffffffffffffffffffffffffff50fffff8000fedff7d50102a80800003fffbb7fffbffffdfffffefea887efc43f7e21fe40158036abfbf00e83ffffffffffffffffebbdf9bbc00000000d07557dfffff
  | 5, 10 => 0x2abefc00001fffffffbb755000aa8000000fffffffffffeaba8e1a1e8ca82111000888000000fffeedfffefffff7ffffffffffffffffffffffffffa9aa07f8842a8000000000000000000000000000
  | 5, 11 => 0x4cc5d7babffdd5ffffffffffffffffffaa8200000fa9aa0550002a80000003fb6a81fef10ff7887f90fa9ff27f8be3fc5f00003fffffffffffaa820797800000000000155f7fffffffffff55040fffff8000
  | 5, 12 => 0xffffffd54103ffffe0003ffffffffffffffffffff5cd5f7bbbffdddfffffffffffffffffffaef7e6efffffffd54102be4a0000031155ee0def200200000fffffffffffeaa08000017357c8eeff8777fc7ff8
  | 5, 13 => 0xfffffa7ffd43ffff1fe43fffffffffffaa8207f90ffffffffffffffffffffffffbb7fffbfaa8000000ffffffd54103fffffe5e3fffffff5deffffffe6efffffffd54103fffff9bbffffffff5deffffffe6ef
  | 5, 14 => 0xffffffffffffffffffffebdbd7ff1deff8ef7e6efaa0f52540103e01d00003fffffffffffff97c7978af6f5ffc77bfe3bde0003fffffff5defaa82000005cd5f7bbbffdc9bdf9bbfffffffffffffffffffff
  | 5, 15 => 0xfffffffffffeaa0800003ffffff55040fffff8000fffffffffffffffffffffffeaa1fff10fae80668000000000000000001ffff57f3b7affbfd7fdffffffa9ff27f8be2bc4a06440000000aafbf000007fff
  | 6, 0 => 0xfffffffffffffffffffffffffff55040fffff8000e7eecdeefeff77f7fffffea7fc9fe2f8ff7ffffff00000000000155f7fffffffffffff2f8ffffff978fffffffffffffffffffff77e2a1eff10f7f887f90
  | 6, 1 => 0xfffffffffffffffff9bbffffffffffffffffff978fffffffffffeaa0800003ea7fc9f40e8fa0746068ffffffffffe3ffff1ffe000155e000ef00077806fffffffffffffffffffffffffffffffffaa8200687
  | 6, 2 => 0xfa9ff27f8be3fc5f1e5e3fffffff5defaa8200000ffffffd5411fffffe001fea7fc9fe2f8ff17c7978c5eddfeaffff57ffffffffffffffffffff97c0000fffffffffffffffffffffffffffffffffffffffff
  | 6, 3 => 0xefefdffefffff7fffffffffffe9ffff8ff97c7978fffaa87d7403eba019a0040408004000020000000ddfdffd141028a0800000000000aafbf051087fff5895f211010088080000015803601d0700e838687
  | 6, 4 => 0xfffffffffffeaa0800003ffffffffffffffa87f90af6a08544002a20000000310000e0d00706806680af6f5ffc43a3e21d181a3fffffff50e8fa8746068d89df27b8be3dc5f1e5e3ffffffffffffffffffff
  | 6, 5 => 0xfffffffffffeaa080000000000000000000000000efeecdfefefff7f7fffffffffffffffffffffffff5090a0038840080000002bdbd7ff1deff8ef7e6effffffffffffeaa08064417357dee4def777ffe6ef
  | 6, 6 => 0x5600d80741c03a0e1a1fffffffffffffffffffff5cd5f7bb8be1dc5f1e5e0000000aafbf000007fffc5eccdeafeff57f7fffffffeaa1fff10fff8800000000002abefc00001e5e3ffffffffffffffff8000
  | 6, 7 => 0xfffffffffd43ffffffe40000000aafb8000007ff85cd5f7bbbffdddffe0003ffffff55040fffff8000ffffffffffffeba819a03ffffff55040fffff8000aa0a007c0003e00018003ffffff55040fffff8000
  | 6, 8 => 0x341c000001a1fffffff55040fffff800000000000000154571e5e1735396eefbf777dfffff05600d80741c020000003fffffffffffffffffffffffffffffffffffffffffbfbf7ffbffffdfffffff
  | 6, 9 => 0xffffffffffffffffffffffffffffffffaa8200000fedff7ffbffffc5f1e5e3ffffff55040fffff80000000002abefc00001fffffffffffffffaa82066efa32a086efefe22001fffc000000aafbf000007fff
  | 6, 10 => 0x5090a02bbefc1c421fffc88080010000080000000ffffffd54103eba800003fffffffffffffffffffffa9ff27d03a3fc5f181a3fffffff5defaa82000000005578003bd55ffffffc15803601d0700e800680
  | 6, 11 => 0xffffffffffffffffffe43ffffffffffffffffffffffffffd54103ffffe000031155e40040200200000fffffffffffffffffffff37b77febffff5ffffffffffffffffffffffffffffffffffffffffffffffff
  | 6, 12 => 0x2abefc00001fffc00000000000557df8000fedff7ffbffea80800003fffffffffffaa877806faf6a08544003e3a000003bfbf7f51040a8820000000000000000155f7fffffffffff55040ff9280000
  | 6, 13 => 0xfffffffd43a3fffff81a3bfbf7f51040fdfff8000fa9ff27fbffffc5f1ffffffffffffffffffffffffc5eccdeafeff57f7ffffd7357deeefff7717c797800000000000155e21fe43ffeaa1fff10fffdfffff
  | 6, 14 => 0xffffffffffffebbde0003ffffffffffffffffffffddfdfffbffffdfffffffd73428044000777880000ffffffffffe3fffffffe3ffffffffffffffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf00007c7003e3801980303b33389b9dc4dced5ddf32ffce662773313b5177ffc001fff00fff807f80000f007c0383e01c181830033318989cc4c4e545c0c00f31991e8cc8f4a8ebfffffe00000000000000
  | 0, 1 => 0xc0003181188c08c48888003ffffff00fff807f800f0f0f7c739be39cd99983343ce6677b333bdabbbfff000199c00cce00ae003c3c3c604623023122220cd0f3800000000000003c03fc1fe0f8ff07c7878
  | 0, 2 => 0xfff000000000000000003fc3ffc000000000000000cd0f3e66213331095113c0003ffe007ff003f807f0effc800c64006320667c3fc3c0e3e6071f319e6f0effc8000000000000003f4001f7f00333802b80
  | 0, 3 => 0xf00ff01981e0cc0f0a0e03f4001f7f00fbf806f8000cccce06e770373b1777c00001fe000ff0007800fffff0000000000000000003c3181884c0c42444400c0f0800c64006320667c03fc066000330002800
  | 0, 4 => 0xf32f0c666213331095113c03c01fe0e0ff0707860fff0f3800000000000003c03ff18989cc4c4e545c00000ffffffffffffffffcffff39fb9dcfdcedddd0cd003199d88ccec4ae8bffc00c00000000000000
  | 0, 5 => 0xf0effce26e771373b57743f400066700333802b800cdf0c199e10ccf08af1033400066700333802b80f0fffc838e741c73a6777c03fc188098c404c5058ff0ff0000000000000003c03fc1fe000ff0007800
  | 0, 6 => 0x3f13331d9188ec8c4a8883c000df1c623023122220fdfff800000000000003c003c1fe078ff03c78380f00037c718be38c5988b03830389b19c4d8cd599000fffffffffffffffffffc0001ffc00ffe007e00
  | 0, 7 => 0xff00f807ffc03ffe1ffc003c31f18e4f8c726464f00f007f8003fc001e003fc03fc0fc1e07e0f1e1efff0007f8003fc001e003c03fc000000000000000f000007f8183fc0c1e08303800189b00c4d805580
  | 0, 8 => 0xfcdf03e61e0f30f074f0c003fc1f60f8fb07c6878c0ec0c626e13137095713fffc3c00000000000000f32fffe663ff331ff51fc003ffe01fff00fff87ff0cd0f3800c6400632066703b332003190018c8199
  | 0, 9 => 0xf0ffff838ffc1c7fe67fc03fc03f03e1f81f0e1e10f0003181188c08c4888bc3800189b00c4d805580fff000198000cc000a0003fc03ffe0f8ff07c78780320fc19e1f0cf0f8b0f3f0800c68462342313222
  | 0, 10 => 0xf0f0f0fc739be39cd99983c0001f7c00fbe006e00f000f07f8003fc001e00030000c66462332312a22fff0000003fc001fe01fc3c3c3c0e3190718c9999f0f0f0838c641c63266643f400df7f62fbfb16fa2
  | 0, 11 => 0xf02fff8203fc101fe41ffcc83cf9987bccc3dd43b0ff00f807c1c03e0e1e1c3ffffe01fff00fff87ff0f00f0fc7067e38339867c03fc001f0700f838787ffff00000000000000000000001ffffffffffffff
  | 0, 12 => 0xfffffffffffc000000003ffc3cffff7bfffbdffbb0ffff0007fe003ff01fe03fc03ffffffffffffffff32f0c199decccef6aeefffc3c000000000000000ff00007f8003fc001e0000f7ff397b9dcbdcecddd
  | 0, 13 => 0xfff000000003ffe000003c03fc1fe000ff07c7800fffffffffc00000000003c3bf3399b9dccdced5ddffffff800003ffffe0003fffc3dfffe6000000000fff0007f8003ffe01e003c03fc000000ff07c0000
  | 0, 14 => 0xf0f0f7c7213e39099910fc4ccc664623b2312a220cd0f3ffffffffffffffc0000006677b333bdabbbfff0007ffc00000000003c03fc066000ff07c2800f0fcfce26e771373b5777c03fc1fe0f8ff0007800
  | 0, 15 => 0xf00ff07f83e3fc1f0a0e3fffc3dfffe6ffff37fe60fdfff999defefffeaeec3c3c3df1ce6c0c424444fffff07fffe3ffe01fe0000303189b9dc4dced5ddfff000626c031360156003fc03e01f0700d828585
  | 1, 0 => 0x7fff9bfffcdff983fc03e01f0000f838780ffffff8000000010800000033318189cc0c4e445cc0e0c0800c64006320667c03fc1fe0f8000000000c0e0c0800c67136320664003fc1f60f83303c2838
  | 1, 1 => 0xfff000038c001c600660003833201b1d00d8e859df32f0c666213331095110003ffe000ff0007f807f0000000003fc001fe01fc3c3c3df18e4f8c726464f00ff07f83e3fc1f1e003ffc001fff00071801980
  | 1, 2 => 0xfdffffdffffeffffbffff37fce6677bff3fdabbbf00ff07f8263fc1f1e1603c3c3c00000000000000fcdff3ff9feffcff7efec0003c0660783303c283800000ffffffc0000ffffffffffe00703000000000
  | 1, 3 => 0xfff0007ff003ff801f803ffc3cffff7b0000000000f0f0f7c6393e39cd9190003ffe000ff00fff87fff3ff0ce66e173370b57143c3c3df1ce6302312222ff0fff000003ff9fc0003ffc001fff84fff807fc4
  | 1, 4 => 0x7feff7ff7fbf7f7c03fc1fe0f8fb07c6878f0effcffeff40000000000000000e3190718c99990ff00f807c1ffffffffffffc001fff00ff00078000000007ffffc00001ffffffc00dfff62fffb17fa2
  | 1, 5 => 0xcd0f3999d88ccef6ae8bfc3c3dffce6ffe737e66f32f0c666213ff9cdf99bc3c3c39fb9d0718cdddd0cd0f3981188c08c4888bffc00066700fff802b80fff0037ffc03ffec5fe0003fffe003ff001ff81ff
  | 1, 6 => 0xffffff999decccef6aeec00000000000ffffffffff00f007f8003fc1c1e000003ffe000ff0004e805d3f03331d9188ec8c4a88bc3c3c2063190318c8999f00ff0007c1ffc1f01e1fffc001fff00fbf806f80
  | 1, 7 => 0xff0f0f00000000000000303b33389b9d0018c8199f00ff0038063fc1f06063ffc001fff84fffc27fc4ff00007f8003ff801e0003c3c3df1ce6f8e734444f00ff01981e3fc1f0a0e03c3c3c60462f8e732222
  | 1, 8 => 0xf0f0f7e739be39cdd99bc03fc1fe4faff07c7a7affffff80000000032000303f33389b9dc4dced5dd0cd0f3981decccef68eefc03fc1fe0f83303c283803200c0060100300810103ffc3e01f8700fc387c7
  | 1, 9 => 0xfffffffc739be39cd99983fc3fe67f7f33fbfafbf0cd003801c0c00e060e0ffffffffe0f8ff07c7878ff0fff7ff3fbff9fdf9fbc3c3c20e3190718c9999000fffe663fc001ff51fc3c3c3d81884c0c424444
  | 1, 10 => 0xf0f0f7c739be39cc88883c3c3df7ce6fbe736e660f0f0f7c718be39cd988bffffc1fe0f8ffffc78780fdffffdfffc0000000003343ce6677b0018c8199fff0037ffc03ffe01fe000303c266379331bca9b9
  | 1, 11 => 0xfff0007bfc03dfe01fe003343ce66379331bca9b9ffefff8000000000000003343ce6677b000000000ffffff800210001080113ffffff89b9dc4dced5dd0f0f0f7c739be09c5898bc38001ffb00ffd807d80
  | 1, 12 => 0xf02ff07f83e3fc1f1e1e303b3f389b9dc4dced5dd0ff00f807c1cefecebe9fffc00c00000fffb10000fffff07fffe0000000003ffffce00000000000000f00ff0620263fc1f14163fffffe6677b000000000
  | 1, 13 => 0xffffff80100800804080b03b33389b19c4dced5990fdffffc739be39cd999bffc03ffff07fff83ff870ff000007c0003e001e03ffc3ce6677bfffbdabbbf0effcffeff7ff7fbf7f43343ce66719333bdab99
  | 1, 14 => 0xfff0037ffd88000000003ffc001fff62fffb17fa2c0cccce26e771373b5777ffc001fff00ffff37fe6fff0007fff9bfffcdff9bfffffe660783303c2838ffffff8000031373a0003c3c3c20e3190318c8999
  | 1, 15 => 0xf0f0f0fc73981c633999bcc3c3199884ccc425444fff0007ffc00001fe01ffc03fc1f80f8fc07c70780f1fff8013fc009fe09fc3f7ffe00000fbfff8000ffffff800c0400602060703bf3389b9dc4dced5dd
  | 2, 0 => 0xcccce06e74006320667fffc3df1ce6f8e736666c0eccce26e13137095713c3c3c27e77b0718cbbbbf00ff00380601c0306063ffffc000000ffffc00000f0f0f7c739be39cd9998003ffe0007b0003d803b
  | 2, 1 => 0xff00f807c1c00e060e0fffc001fff00333802b80c0eccc800c671373a0667fffffe00000333bd80000000007fffe3ffff1ffe3ffc001fff00c4d805580f0effc800003ff7fa0000000001ffcfeffe7f7e7e
  | 2, 2 => 0xff00f807c1c03ffe1fffc3800189b00ffd8055800fff0ffc7f9fe3fcf9f9c3c003c01c0600e030606ffffff80001c000000003ffc3ce6677b333bdabbb0cd0f39d9dececef6aeec00000001f0700f838787
  | 2, 3 => 0xffffff800000000000003ffffc1ffff8ffffc7ff8fff0007ffc00cc000a003c03fc3fe0f9ff07cf879f000f07f81e0cc0f0a0e3c03fc1ff8fcffc7e7c7c0cd0f3800000ccef60003c03fc1fe0f8c404c5058
  | 2, 4 => 0xff01981e0cc0f0a0e3ffc001fff07fff807f87fff000626c03ffe015603ccbc3189884c4c425444f32ffc0000000000000003fc3fe01f1f00f8f879ffff0007ffc03ffe01fe03ffc001fff07fff83ff87
  | 2, 5 => 0xf0ffffc73ffe39ff99fc003c3c000e60007300660cd0f3998de4ccef6a6e703b33399b9dccdced5dd0f0f0f7e739bf39cdd9983fc03e01f07ff07c78780f0f0f038c67e39cc66643343ce00319333bd8199
  | 2, 6 => 0xf02000020000100004003c03c01fe0e0ff00078000fdf0f0000000000000003fc03e01f07ccfc3d7c70f0f0f7c7213e39cd9913fffffe60462302312222fff0007e7c03f3e01de0303b33389b19c4d8cd599
  | 2, 7 => 0xf0f0f78739be39cd99983c3c3d81884f8e734444fff0007f9c03fce01ee003f43ce6677b333bdabbb000fff8003e0001fe01e3cfc0019fb00cfd805d800cd0f3999c00cce00ae03fffffffff00fff807f80
  | 2, 8 => 0xc00ff07f83e3fc1f1e1e3fffc31fff84fffc27fc4f32000666003330015003fffff200000000000000fff0007ffc03ff801f80303b33399b9dc4dced5ddf32f0c7ff39bff9cdf998fc4c0c764623b2312a22
  | 2, 9 => 0xf0f037c738be39c599883343cf99884333bdd444ffffff999c00cce00ae0303b33189b9cc4dce55dcfff0f3839c6c1ce366e6fc03fc1f60f8fb07c68780000007fffffffffe000303b33389b9dc4c4e545c
  | 2, 10 => 0xcccc800c640063206643fc03e01b0500d828585000fff8002740013a01743343cc6677a333bd2bbaf0f0f0ffffffffffffffffc3fc1ffcf8ffe7c7e78000f0c000210001080110303c0df04e2f82716262
  | 2, 11 => 0xc0eccce26e770373b1777ffc03e09f0704f8397870ff00f007c1803e0c1e1bc03fc1fe0f8ff07c7878f00ff07f83fffc1ffe1fc003ff20009d0004e805df000f07f8003fc0f1e000003c31ffffffffffffff
  | 2, 12 => 0xffffffff8003fc001e003c03fc1ffcfeffe7f7e7ec0eccce20e67107334767ffc001fe700fff807b80fff0007dfc03efe01be03c03fc1fe0ffff07c787fffffff8000001000000003f43ce00000000000000
  | 2, 13 => 0xc0ecfce26e771373b5777ffc3c1fff78fffbc7fb80cd0f0999de4ccef2aee7ffffc000000ff07c0000000ffffffc00001fffe00003c3181884f8c724444c0eccce26e131373b5713fffffe00301000000000
  | 2, 14 => 0xf07d81e3ec0f1a0e3fffffc00000000000000f32f0c7fffffffffffffc3c7c3df1ce6f8e7366660fdfff999decccef6aeefffc001fff00fff802b80ffffff8003fc001fe01fc003ffe00000000000000
  | 2, 15 => 0xf020007ffffffffffffff03b33389b9dc41ccd1d9f00ff07f83e3ff1f9f1f03fc03e01f0000f800780000fff8003fc001fe01ffc03fc1fe0e0ff07c7860f00ff07f81e3fc0f1e0e3ffc001fff00fcf807780
  | 3, 0 => 0xf00ff07f93ebfc9f5e9ebffc3c1fff78000000000f00ff07e03e3fc1f1c1e3fffffe00703003818383000fff8003fcec9fea9fc0003c3fffffffffffffffcf0007ffc03ffe01fe0303b33389b9dc4dce8199
  | 3, 1 => 0x7ffdefffef7feefc03fc1fe098ff04c7858000fff8003fc000f600ec3343ce7677b333bdabbbfff0007ffc03ffe015603ffff3e000000000000000cd0f3999decccef6aeefff8001fff00fff807f80
  | 3, 2 => 0xffff0f000003fffcc0003c03fc1fe0f8f707c7878ff0fff7f83e3fc1f1e1e03f7c3df7fe6fbff36fe60f0f0f7c138be09c5898bff7ffe00000000000000fffff07ffc03ffe01fe03fc3fc1ffcf8000000000
  | 3, 3 => 0xff3f0f66721b3390d591bc003c1fe078ff000780000c0f0800c64cc6f20667f03fcdfe4faff27d7a7af0eccce26e771373b5777ffc3fe0ff1f07f8f9f9ff0eccce26e771373b57743343ce6677b333bd8199
  | 3, 4 => 0xff00f801c0c00e060e0fccbff1ff8fcffc7e7c7cf00f00660203301014100303c3df1ce6f8e736666ffffffe66213331095113ccbc3000000000000000f00ff07fffffffffffffc000001fe0f8ff07c7878
  | 3, 5 => 0xf00fffff83fffc1ffe1fc003fc0000f80007c00780f0f0f7df39bef9cdb9983c3c3df7ce6f8e736e66f000f01981e0cc0f0a0e3ffc001eff00fff807f80c0eccce26273131395173ccbc3199884c4c425444
  | 3, 6 => 0xfd00f807c1c03e0e1e1c3fc00e01f0300f818783f00ff07f83e3fc0f1e0e3fffc01fffe0ffff07fe0f320007fe003ff001f003ffc001fff00fff807800f00ffc7f83f3fc1f9e1f0000001f7ffffbfffefff
  | 3, 7 => 0xf0fff7df3fbef9fdb9fbffc00ffff03fff81ff830000f0800064000320067fc3ffdf1ce6f8e736666ffffff807c1c03e0e1e1c3fc03e000000000000000f0f0f7c718be38c5988bccbc306677bccc422bbb
  | 3, 8 => 0xfff8003e0001f001e3c033c1fe0f8ff07c7878000fffe663ff331ff51fcfc40cc764623b2312a22000fff0003f8001fc01f83c400c764623b2312a22fcd0f3ff9deffcef7eeec3f400066700fbf802b80
  | 3, 9 => 0xd0f0818c640c632266703b33389b9dc4dced5ddc0eccce06e770373b1777ffffc1fff00000000000ffffff838c641c6326667c3c3c20000000000000000e00ce26e771373b5777ffc001fff62fff807fa2
  | 3, 10 => 0xf0f007c7383e39c1998033c3ce6677b333bdabbb0cd0f39991e8cc8f4a8e8003c01f60e0fb0706860f0f0f0820c641c6324667fffffe000190000c80190cc0f3999decccef6aeeff3c3ce6e77b373bdbbbb
  | 3, 11 => 0xffff0f7ffc03ffe01fe03fffffe00000002010000fcdff3999decccef6aeefc03f01fe0f8ff07c78780f0c0f7c739be39cd99983c3c31f1ce4f8e726664ffffff820000100004003ffc3cffff00fff807f80
  | 3, 12 => 0xcd0c3999decccef6aeefff4001fff00fff807f800f0f0f7fffffffffffffc000001f1ce6f8e7366660fd0f3fdfdefefef7beeffffffe00000ff07c00000ff00fe67e1f33f0f5f1c337fcff67fbfb3fdebfb
  | 3, 13 => 0xcd0f3999deccc8f4a8ebc383c20e3190718c9999fff000198003ffe00a000003ffffffff0007fffff0f0f0f78739bc39cd999800000199884ccc4254440cd0f3981decc0ef68eec03303181b84c0dc245c4
  | 3, 14 => 0xffff007fff80000000000303ffe604ff3027fa27f0f13331d9188ec8c4a88b03b30389b99c4dccd5d93f1333199188cc8c4a88bf3fffe00000000000000f00ff07f83e3fc1f14163c3c3c2083190418c9199
  | 3, 15 => 0xff00f9dfd9cefecebe9fffc003fff01fff80ff81ffff0fe67e1f33f0f5f1fffc001ffffffffffffff0000007ffc03ffe01fe03ffc3c3fff19fff8cff99f0f000038c001c6006603ffc00dfff02fff817f82
  | 4, 0 => 0xfff0007ffd83ffec1fe833ffffe00000000000000c00c0c626213131095113c0bc3199884ccc425444c0efcce26e771373b577400003e000070000380070f10037fffffffffffffc3343ce66762333b12ba2
  | 4, 1 => 0xfffcff800000000000003ffffc1fe0f8ff07c7878000fff9d93fcec9fea9fc337ffe667ff333ffabff0000f38001ec000f600ec3fc03e01fff00f8387fff00ff07ff3fbfc1f1f9fbfffffe00000000007fff
  | 4, 2 => 0xfff0007fec03ff601f603c03fc1ee0f8f707c7878f0f0f0e7ee773f73b7774003ff2000fd0007e807d00f000800c040060206073fc001fff00fff807f800cd0f3999c64cce32ae67c3c3c27e77b3f3bdbbbb
  | 4, 3 => 0xff2f0f7e739bf39cdd9980c3c3191884c8c424444fff0007ffc03ff601f60003030381b19c0d8cc599f00ff07f8383fc1c1e183c3ffc3fe3f9ff1fcf9f9f000f00380601c0306063fffffe00007000038007
  | 4, 4 => 0xfffffffffffffc1f1e1e3ffc001fff00fffc27fc4ffffffffffffe39cd99983c3c3df1ce6000000000cfefcffe7ffc0000000003f43ce6677b333bdabbb0f0fff00000000000000003c003ffffffffffffff
  | 4, 5 => 0xf0f0f0838c673f73b7777fffffe00000f8e730000ffffffffffff1373b5777fffffff9fffffffff7ff000000666213fffffffff33f3ff89b9dc4dced5ddffffffe26e77fffff57743c3c3c00000f8e730000
  | 4, 6 => 0xfffffffc73980000000003c3c3dffffff8e737fff3f13331d9188cc8c4a88bffc3ce00000fffbd80000cd000199c00000000003ffffcfffffb000000000cfefcffe7ffff3fffdffc00000066000330002800
  | 4, 7 => 0xffffff80100bffffe080bffffffffffff80706060fffffffffffcccef6aeeffc3c3c00000ffe730000ffffffe66210000000003f37fc1fe7f8ff3fc7bf8ffffff800003ffffe01fc000000000fffffffffff
  | 4, 8 => 0xfff800274001fe0174000001fffff000000000ff0fff7f83e3ff9fde1e3fffffffe0f8ffffff878f0effce26e77ff7fb5777fffffffffff000007fffff00007ff003fc001e0003f43cff7f7b000000000
  | 4, 9 => 0xc00fc07e03e3f01f1c1e3c08001fffff040007ffff0f0f0838c67ffffffffffffffe00000ffffffffffffffffffffcc08c48888000001ffbfd000007dfdf32f0c666210000000003fffffff00e0000000000
  | 4, 10 => 0xf100300100bfffffffffffc001ffffffff807fff0f0f0f7c739be38c5988bfffffe6677bfffffabbbffff0f7c739bfffcd999bf37fcffe0f8ff07c7878fffffffe7ffff3fffdffffffffff1ce6fffffe666
  | 4, 11 => 0xffffff800000c08c400033ffffe00000fffff8000fff0f3999dec000000003ccbc3199884fffffffffffffff807c1fffffe1e1fff7fffffffffffffffffffffff800003ffffffe03ffffffffffffffff8000
  | 4, 12 => 0xccfcfffbffff1373b5777fffffffffe6000000000ffffff800003fffff5110003ffe000ff0000000000cd0f3999deccce00ae03fffc3dfff00ffff37f80ff0fff7ff3f8000000003fffff200000ffffe8000
  | 4, 13 => 0xffffffffff9bfffffff9800000000000fffffe666fcdff3800003fcff600003343ce66078333bda838ffffffffffffffe01fe003c0001f1c00000000000ffffff999c00000000003fffffe000ff000000000
  | 4, 14 => 0xffffffffffffffff1ffe03343ce66700333bdab80f00ff07f83e3fc131e163fffffe00000ffffc0000fffffffc739bffffe0003ccbc3000000ccc420000000fff807ffc001fe1fffffc001f7f00fff806f80
  | 4, 15 => 0xf0f0f7c739bffffffffc00000000000f8e736666f00cc07f8263fc131e163fffffffffff333802b800000007ffffc00001577403c003fffff00180ffff0000007f83e000001e1e3fffffffff00fffffff80
  | 5, 0 => 0xfff0f3fffc00000000003ffc3cffff7b333bdabbbfffffffffffffffff57743c3c3df1c00f8e006600ffffff800003ffe000003fffc3dfffe6fff807f80ccfcfffbffffdfffffffffffffe000fffffff807f
  | 5, 1 => 0xf80001fffffffffc3343ce6677bfffffffff000000000000ccef6aeef3ff33f89f9fc4fcfd7dffffffffffffc1c632666433400000000000000000ffffffe26e74000000003fffffffffffff0007800
  | 5, 2 => 0x3e0e1e1ffffffff7fff0000000000fdf0f000003effcc0000000ccc00062000310022c0ecccffffff1373bffffccbff1ff8fc0000000000000001d9188ec8c4a88800000060060300302020
  | 5, 3 => 0xccfcff800003dfffe00003fc03e0000000f838000fffffffc7003e380198003c3c3df1ce6f80706060c0ecfcfbeff7df7fbf7f7fffffffffff3303c28380f0f0f7c739be38019803fffffe00000fffffabbb
  | 5, 4 => 0xffffff801c0fffffe0e0f33f333eff9df7fceffddffeffffffffffffffffffc03fc1fe0f8ffe7f7e7efffccce26e771373b5774003ffe000000007f8000c0efccfe6ff7f37fbd7f430303de1ce6f0e736666
  | 5, 5 => 0xffffff800003ffffe0003fffff3ffffdffffefffdffffcf800003ffffe0003ccbff000000ffc7e0000000000000000001fe01fffffffffe0f8000000000fffffffbffffffffffffffffc3c00000fff800000
  | 5, 6 => 0xff0fff7f83e0000000003ffc3cffff00fffbdff80ffffffffffff3310951100000000e3190000019990000007ffffc00001fe03fffffe660780000000000000000000033310951103f7ffff1ce6fbfffe666
  | 5, 7 => 0xcd0f3fffffcccef7ffffc3c3c2000000718c8000ffffff838c67ffffe6667fffffffe7fb000000000fcdff3ff9fecccef6aeeffff333fff9dfffceffdd0000f0000000cc0f00000000001fff00000007f80
  | 5, 8 => 0xfffffffffffc03e0e1e1c3c3031f1c84f8e426644fffffffffffc00000aeeffffffffe000ffffff800ffffff80000003e0e0003fffffffffff001808181000f00000000000000003fffffc00000fffff0000
  | 5, 9 => 0xffffffffffffffef7feeffffffffff00fffff8000fcdff3800000000000003fff333fff9dc4dced5ddcfe0007e7c03f3e01de003fc03ffffff00f83ffffff0fff7ff3fbe39cd999800000001f07fffffffff
  | 5, 10 => 0x7ffffc00000aeeffff33200000000000000fffffffffffc00e060e0fccbc31ffce6ccc427e66f0ecccffee77ff73bf777ffffcfffffbffffdfffbf000007f800000000000000000076462000002a22
  | 5, 11 => 0xcc0c3981decc0ef68eefffffffeffff000000000f00000000000000000003f34001fe700ff3807b80f00ff07f83e3fc1f00003fffffffffff000007878000000000003ffef7feeff3fffe00000fffff8000
  | 5, 12 => 0xffffff800003ff7fa0003fffffffff7bfffbdffbb0cd0f3999decccec4ae883f7ffff7ffff8e736666ffffff8000001c632000030000c60462000000000fffcfffffffc0000000003343c066778333bc2bb8
  | 5, 13 => 0xfffff07ffc03ffff1fe03fffffffffff000007f80fcffffffffffffffffffffff333fff9d000000000ffffff800003fffffe1e3fc3ffdf1ce6ffe7f6666ffffff800003fffff999bfffffe60462fffffa222
  | 5, 14 => 0xfffffffff3fbffffff9f83c3c3df04e2f8e736262000f00000003e01c00003fc3ffdffcfeff07c78780f0f0f7c739be39cc0003fffc3df1ce60000000000cd0f3999decc08c4888bffffffffbfdffdfefdfd
  | 5, 15 => 0xf0fff7df3f8000000003ff7ffe00000fffff8000ffffffffeff7ffffff7f7ffc001fff00f8e00660000000000000000001ffffc3f3f38fb9dc7dceddddf00ff07f83e01c0306060000001ffcfe000007e7e
  | 6, 0 => 0xffffffff9feffcff7efeffffffe00000fffbd8000f3efcce66e773373b5777c03fc1fe0f8fffffffff000f0c000213ffffffffffffffe66078fffffa838ffffffffffffeffffbfff33c001eff00f7f807f80
  | 6, 1 => 0xfffffffffffffffff999bfffffffffffffffff878fffffffffffc100004003c03fc1f00e0f80706060ffffffffffe3ffff1ffe0003ffe000ffccc7fd47fcfffffffffffffffffffffffffffffff000000787
  | 6, 2 => 0xff01981e3ec1f0a0e03f7ffff1ce6000000000ffffff80001fffffe001fc03fc1fe0f8ff27d7a7ac0efffe26fff137ff57fffffffffffffff07c0000fffffffffe77fff3bff743f7ffff7fff333bdabbb
  | 6, 3 => 0xcfefcfe26e77f3fff5777ffffc1ffff8ff07c7878fff0007c7003e38019800c040c006000030000800ccfcff800000000000000000001fffff0718cffff0000f00000000000000003fc03e01b0500f838585
  | 6, 4 => 0xfffffffffffc00000a88bffc00dfff62fff807f800f0000000000000000000300000604003020022000f0f0f7c0383e01c18183fffffff00e0f80706060c00cf07b83e3dc1f1e1e3fffffffff9dfffffffdd
  | 6, 5 => 0xfffffffff3f80000000003c400c00402002010202cfecccfe7e77f3f3bdf77ffff3ffffffffffffffff0f0f0838c640000000003c3c3df1ce6fce737666fffffffffffc0000066643343ce60462333bda222
  | 6, 6 => 0xff00f9dfd9c03e0ebe9ffffffffffffff3fdfbfb0cd0f39981e0cc0f0a0e0000001f7fff000006fffc0ecccfffffffffffffffffc001fff00fff8000000000007ffffc00001e1e3fffffe6677bfffff8000
  | 6, 7 => 0xffffff999c03ffffeae00000001ffff8000007ff80cd0f3999decccef60003fffffe00084fffff8044ffffffffffffe380198003f7ffe00000333bd80000000007c0003e00018003ffbffe00000fffff8000
  | 6, 8 => 0x7c1c000001e1ffffffe00000fffce8000000000000003fc1f1e1e0334302667193338cab990ff00f807c1c000000003ffffffffffffffffffffffffffffffffffffeaeef3fbf3f89b9dc4dced5dd
  | 6, 9 => 0xffffff7ffffbffffdfffbfffffffffff0000c8019fcdff3ff9feffc1f1e1e3fffffe00000fcfff80000000007ffffcec8c5fffffffffffffff000006666f32f0c7fffff33109fffc0003c3fffff0000cffff
  | 6, 10 => 0xf0f0f0fffffc1c633fffccc0c0010000080000000ffffff800003e38000003ffffffffcfeffe7f7e7ef00ff07c0383fc1f18183fc3ffdf1ce6000000000000fff8003ffffffffffc3fc03e01f0700f800780
  | 6, 11 => 0xffffffffffffffffffe03fff3fffffffffffffffff0effc8000031373a000030000c00000000000000fffffffdffffeffffbfff33b33fe9ffff4ffff7ffffffffffff9bfffcdff9bffffffefffff7fffffff
  | 6, 12 => 0x199dec00000aeec00000000000fffff8000fcdff3ff9fec000000003fffffffffff0007f807f0f0000000003e380000033fbf3e00000000000000000000000003fffcdff9bfffffe00000ff0000000
  | 6, 13 => 0xfffffffc0383fffff81833fbf3e00000fcfff8000f00ff07ffffffc1f1ffffffffffffffffcffff7ffc0eccce26e77ffffffffc3343ce6677b3303c2838000000000003ffe01fe03ffc001fff00fffffffff
  | 6, 14 => 0xffffffffffffe39cc0003fffffffffffffff37fe6ccfcffe26e77dffff577433400000000333800000ffffffffffe3fffffffe3c3bff3ffbfdc4dced5dd
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 82 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 82 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 886 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 886 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 886 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 886 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 10 0) :: stateWiresD n (ids >>> 10)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 10 0) :: stateWiresS n (ids >>> 10)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 18
  | 6 => 137
  | 7 => 262
  | 8 => 135
  | 9 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf5c1b3a7f2aec934eed339e5e9d9c76cdd0dc712ccffe1a6be46abf4a425c351a112d8de9cfa96467356df956d7f084864aa06806348fa2961cde9d82ee66ab11ed885451be317f2
  | 6, 0 => 0x7039446a6b804a6c6948782d692ced2c683eb2726806a77e67dd0b265f3e7bea5b5fecf959c07e3558eecd3453679f544f4585c44f30967e4e400ab049d8ae9e48a27ba64884ec5b479e104e478e3946456c188543d401154306b21b42237d1b4000cd713dffe60b3d341bad3c1b2cfb39a3bab1378053da36ae0dfc33727bc332f825e9329c5cf831d3108e31b8ce6830bd87992e9578e22ce5feb12b18379e297853a5259a1639242abbcc2081899f1f2b4b1e1c91f30e19ebd1e71962fb6a189d304617c0eeca1731e4aa164f622c159f655b1590784614e6531a13c81993109443d71063eb920d31dab00ba8322e095515fe071f4b520684f5ec03b89f9c
  | 6, 1 => 0xe36a9b9ce105cccedf613bbddd448d66d94fca9ed8f8e33ed8b5bd75d7174b3bd5f937afd42cbb62cfe0bbadcf072d39cd0468c1cccdd13ac9b68decc95d90adc9461786c8e5757bc8a47e6cc47fd83ec1d534c0bbba17bdba175611b90032f8b8d5d0b6b5aa720eb19bd462b14520c3afd863eeaf7c7758ae48b3d0a8c33cada731f2b5a716adefa6adfe6ba5f2b5b2a46df90da31f5a1fa1ba1014a1373b579ee1435e9eb2dab89e8589199a584fad99a54a0294df55ba915c4db490b07b148fa980f28d8d70588d88e2348c94827d87d252038719cd1f86ee3e0d864e7e5c825417c38175a0327fdae69d7fd213b579a5d5e278786a7a721d79f57131eff7
  | 6, 2 => 0xfe87caf5fbf0da09f8eac0dbf07d33b4f03c5f1ced863cbce7a831ece6395c54e3f6b3f3
  | 7, 0 => 0x2bfb7e282b41ce8e2b2a4f652b178ea029945780297727f428a985ec279ef9052779228e26f25c7726a1c28d26538ff225de2f8a2550c92d24e14488237cdf7522ee67972277646120e0c95520c8f8f21f7e77fa1f3c79491f10b8581cf51ab41ce5487f1cd9d5571cbc460c1c92a7e71c05c4071bec759a19a3723619155cdb190919c817bf34b4173e0bcc1686e597165ad6cc14a557e0135a3e861310f519124b79a312373fbc10c14a93105286ac0fb1ac4f0fb091780facef040e323ba40e0c416c0ae567ad09961dd309380fd40917082808771d4f072f7f9a06eb8bf206d3b6a9060a6a3f05adbcb60484cc9b042767ea02dd7276016a1bc8014b17eb
  | 7, 1 => 0x64a9d9df6401096263e0daa36356ec7e632d2c43631af7e96281807e61c4ca09607c51dc600607095cadf2545c09abb45bc1c96e5b2597be5ac2e8765a85d80d5a15ffd0594dd89e568b7174563739e554096d66537fc3c352dad34452c2d720521a63b15208f0df51b27c0b4f794c924f3c8e674f0099aa4ddd2f934cafc42b4c680dc64c3c81fb4647bf7943c02be1435e8ee64128b85840eee6cc3f14ab323ef6a9d93e06d4c33d6446dd3cfc16b03c760c233c1464d739b192d6399dd5c53993dd4b377d4003365cf2cc3601daeb35d9535e3459391a33fc96d03252a87530e893b330a1cc8730166e8630121abc2f9746aa2df7d7e62d3c4e342d2626e5
  | 7, 2 => 0xa2685d91a25ae027a1a7d30ca14239e0a13bc272a0d8e4b1a05e25eaa013d6159fbe66399dede79d9d94ea5e9d5503c29d36be5a9d1ccf2c9c67d02f9bf43cc698c00d4498b85969960e62e59236fb1a9113a2ba8ff1716e8fd3b1708ce7f2e48b09eb378a89fb0788652c9a87f8a546872cd48f85d32e13848e986f844cf008840c726383b5fb2483b3d10982cfc2878193156e8159c9f07e51540e7cfa965e7b9dbcdc7b4e07a07b100cba7ae5581c7adbeb3478e7b3597756b3d075f169c572e1c68c72bce2ca7239b36f70e136966ef191506d9ea8cd6cefaba06c1497e86b764f6c6af397156ab79a87690efa2d68b56da168232d91677801c764e7d4c5
  | 7, 3 => 0xf37b5fc6f0c94cbfefb3cd1fed9a551becd489f7eb693e5bea86bbdde9dc2280e7ff7344e4cb9d88e4a20d95e3d9d697e3240b5ce1693461dfa314f0df613bbddebbbe49dd8c6fafd9c403e7d9552c5ed5e03dc8d5a55729d2bf24a6d02833bacfea38d4cf1a3797cdf4cdc0cd221a8cca9d12e7ca9c3bbaca70b046c9ee62aac9cbe29ac61e73d1c473b8cdc46d3a9bc1bd966dc18ecd98beb1e16dbea94c1bbc869da1bb1bf235b983bdf2b948e646b7df36a2b7a1f54db7433cc3b39cf135b398956eb354a1c6b288bb04b1b260fdb1881e6eb17be717b01f7f16ad87244facc10d92ac3a2154ac14422da9685905a943994da6fd5835a62b8d48a493e6ca
  | 7, 4 => 0xfe94d8f7fdafad56fcf53b58f8d1239af6a03ef0f641c472
  | 8, 0 => 0x5b642e405a85d80d5843cc1457071c3855ca6f1f5288adbf4fd5168d4f47666b4d1f0d0a4a0329c54732c7a14719203d46710d20451890474328eb0141a5e61041270551404bf1993f2081f13eeef4383d4653de3cecc7523c5a874238e13390378e462f36b8da2f36650291343d60ba3211bcff2efa42272e4d59812df04a142dc2dfc42d85324f27b71d742779228e2651bd6226404a902550c92d237cdf752337f35b230d28dd209f67771c4f9d401795e8971526407d13741cbf134c04e311f56dd8113370610dd52f760dcb36fc0c0d30c80bfe0a830a944c7d0a39349c09170828089092cb0833f081068a022604d926380449746d02364b0c011ae94c
  | 8, 1 => 0xf3b5d1abf3481209f11ca230f023cf4beb693e5bea804462e7484ecae2699555e1693461debbbe49ddcd7784dd4e61d9dcae7700db22e5a3d5e03dc8d5a17579d2cc32a8d12c9509cd087d4bcc1e29fccbf8a2e1cad798a1c7b2b977c28895cfbe137c31bbd8456eb8d96746b398956eb2f317fab288bb04ad8c860faa179779a9dcb0daa87d0737a7b45779a4219285a1f93924a1c2e01d9ea809f798e75f9c92e93b1e92e0a5cc90bdf7528dbb17a387d44ae6878bfb7785e9baae80f867437d7af2fe7b34b1e678cb407b789c2ad6769239d875df2cbd75799391744b2fc673f5bfea716e180b709f29e0650d0185640b0b2163e0daa3611f4c9560060709
  | 8, 2 => 0xfdcbb131fdae81a5fbb07c3ffad91c3efa15893bf8d1239af50052a3
  | 9, 0 => 0xfbb07c3fcd087d4bb2f317faaa1797793f2081f1343d60ba
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x328a10000098450800004212040000009142000010a8a100000144508000007228400001511420000200a81000009415080000422284000001914200001a8a010000041450800004a2284000020114200000308a100001804508000062a28400d860114300422304a18060058450c01904022860085460943004c3008a18032084450c01b02c2286005860114300421008a18006498450c01008c1286009816114300
  | 1 => 0x640800000000840000001202000000000000000008a08026498450c0000a022840000251402000002a8a100000c8200800008a28040000460942000010a4a100000c1450800008a028400003611420000190421000014125080000282a04000054010200001a88a100000802408000080aa04000034050200002828a1000009054080000282004000021080200000148a100000c8450800002c2284000006914200
  | 2 => 0x808a100000594508000064a28400002651420000000680800000a5408000040a28400003011420000034a8100000d545080000000a8200000095020000212481000000021040000682a04000000014100000a2a81000000014040000092a04000000094100000000808000000350400004aa28400000001610000000400800000001840000002a020000045502000000007080000005004000000024200000000a100
  | 3 => 0x1888a10000115450800006ca284000000100100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x6051628489101c00606142030404080
  | 6, 0 => 0x4688e1e428070e2a78f9e3a70d902a68699305cb15284c911203c70d
  | 6, 1 => 0x3cb87ad4484a2a227162b36a8ca320510a428a511950653a64a9081c
  | 6, 2 => 0x6e8d69f32ad1363c515b540d109c3264fb32878fb244c0795626582f
  | 6, 3 => 0x4684c9c2ae982040d073438851b91c55c32608da0e3c48836368d01b
  | 6, 4 => 0x1528418152a3901e
  | 7, 0 => 0x8b09fbb86f4a1c890de3d76ee11976f1dc176520237ef9e3d30f1dbb
  | 7, 1 => 0x1ef5dab768e1ca7678949771503c8d0ddbb76eddc8391e33b4072319
  | 7, 2 => 0x46ece3c9f062ac40f27267f198317715d9c4135da38235e3b98f9e4b
  | 7, 3 => 0x3955e2298eea43a6ed1c690f1dbc38edf9ea4eddcca255e3c40ee843
  | 7, 4 => 0x32f203b7700a3c4d011ce436a53f292acd87681dbbaef96d636ede3e
  | 7, 5 => 0x77751147cf0fbb650214c394a2bbb8f1e4c9101d99796e64b291de3b
  | 7, 6 => 0x7705e61a582fbb763ddbb7900ca3788de3b28f9e5232eef30766503b
  | 7, 7 => 0xc4f9047a4f21bba518ac87af10bb771de1076669462879e479ceca3b
  | 7, 8 => 0xcd2c6ec83b
  | 8, 0 => 0x78f1e3bb74a2bc78ee04878f244b78f1e3c7905e3e76f1e4078f1e41
  | 8, 1 => 0x8cf21bc7919ec08131e4678f1e3c78f1e4e78f1e3e78fa43c76f1f3b
  | 8, 2 => 0x87221c68cede3b78f1e3c80f1e43790de4878fe33c78f9e4878f21bb
  | 8, 3 => 0x78f1e3e78edf4378ede3c8d01dbc78f1e3b78f1e3c78ede3c78f23bc
  | 8, 4 => 0xf203c78f1dbc
  | 9, 0 => 0x1e3c78f1e3c
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_125 roots_125 8 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_127 == dom_127) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 130 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 128 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 130 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_176 : ∀ i, 176 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_208 : ∀ i, 208 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_224 : ∀ i, 224 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_256 : ∀ i, 256 ≤ i → i < 272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_272 : ∀ i, 272 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 304 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_304 : ∀ i, 304 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_320 : ∀ i, 320 ≤ i → i < 336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_352 : ∀ i, 352 ≤ i → i < 368 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_368 : ∀ i, 368 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 400 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_400 : ∀ i, 400 ≤ i → i < 416 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_416 : ∀ i, 416 ≤ i → i < 432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_432 : ∀ i, 432 ≤ i → i < 448 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_448 : ∀ i, 448 ≤ i → i < 464 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_464 : ∀ i, 464 ≤ i → i < 480 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_480 : ∀ i, 480 ≤ i → i < 496 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_496 : ∀ i, 496 ≤ i → i < 512 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_512 : ∀ i, 512 ≤ i → i < 528 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_528 : ∀ i, 528 ≤ i → i < 544 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_544 : ∀ i, 544 ≤ i → i < 560 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_560 : ∀ i, 560 ≤ i → i < 576 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_576 : ∀ i, 576 ≤ i → i < 592 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_592 : ∀ i, 592 ≤ i → i < 608 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_608 : ∀ i, 608 ≤ i → i < 624 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_624 : ∀ i, 624 ≤ i → i < 640 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_640 : ∀ i, 640 ≤ i → i < 656 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_656 : ∀ i, 656 ≤ i → i < 672 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_672 : ∀ i, 672 ≤ i → i < 688 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_688 : ∀ i, 688 ≤ i → i < 704 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_704 : ∀ i, 704 ≤ i → i < 720 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_720 : ∀ i, 720 ≤ i → i < 736 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_736 : ∀ i, 736 ≤ i → i < 752 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_752 : ∀ i, 752 ≤ i → i < 768 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_768 : ∀ i, 768 ≤ i → i < 784 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_784 : ∀ i, 784 ≤ i → i < 800 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_800 : ∀ i, 800 ≤ i → i < 816 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_816 : ∀ i, 816 ≤ i → i < 832 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_832 : ∀ i, 832 ≤ i → i < 848 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_848 : ∀ i, 848 ≤ i → i < 864 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_864 : ∀ i, 864 ≤ i → i < 880 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_880 : ∀ i, 880 ≤ i → i < 896 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_896 : ∀ i, 896 ≤ i → i < 912 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_912 : ∀ i, 912 ≤ i → i < 928 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_928 : ∀ i, 928 ≤ i → i < 944 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_944 : ∀ i, 944 ≤ i → i < 960 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_960 : ∀ i, 960 ≤ i → i < 976 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_976 : ∀ i, 976 ≤ i → i < 992 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_992 : ∀ i, 992 ≤ i → i < 1008 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1024 : ∀ i, 1024 ≤ i → i < 1029 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 1024 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1029 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 z6_240)))) (range_split (range_split (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304)) (range_split (range_split z6_320 z6_336) (range_split z6_352 z6_368))) (range_split (range_split (range_split z6_384 z6_400) (range_split z6_416 z6_432)) (range_split (range_split z6_448 z6_464) (range_split z6_480 z6_496))))) (range_split (range_split (range_split (range_split (range_split z6_512 z6_528) (range_split z6_544 z6_560)) (range_split (range_split z6_576 z6_592) (range_split z6_608 z6_624))) (range_split (range_split (range_split z6_640 z6_656) (range_split z6_672 z6_688)) (range_split (range_split z6_704 z6_720) (range_split z6_736 z6_752)))) (range_split (range_split (range_split (range_split z6_768 z6_784) (range_split z6_800 z6_816)) (range_split (range_split z6_832 z6_848) (range_split z6_864 z6_880))) (range_split (range_split (range_split z6_896 z6_912) (range_split z6_928 z6_944)) (range_split (range_split z6_960 z6_976) (range_split z6_992 (range_split z6_1008 z6_1024)))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_176 : ∀ i, 176 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_208 : ∀ i, 208 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_224 : ∀ i, 224 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_272 : ∀ i, 272 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_304 : ∀ i, 304 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : ∀ i, 320 ≤ i → i < 336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_336 : ∀ i, 336 ≤ i → i < 352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_352 : ∀ i, 352 ≤ i → i < 368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_368 : ∀ i, 368 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_400 : ∀ i, 400 ≤ i → i < 416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_416 : ∀ i, 416 ≤ i → i < 432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_432 : ∀ i, 432 ≤ i → i < 448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_448 : ∀ i, 448 ≤ i → i < 464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_464 : ∀ i, 464 ≤ i → i < 480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_480 : ∀ i, 480 ≤ i → i < 496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_496 : ∀ i, 496 ≤ i → i < 512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_512 : ∀ i, 512 ≤ i → i < 528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_528 : ∀ i, 528 ≤ i → i < 544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_544 : ∀ i, 544 ≤ i → i < 560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_560 : ∀ i, 560 ≤ i → i < 576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_576 : ∀ i, 576 ≤ i → i < 592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_592 : ∀ i, 592 ≤ i → i < 608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_608 : ∀ i, 608 ≤ i → i < 624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_624 : ∀ i, 624 ≤ i → i < 640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_640 : ∀ i, 640 ≤ i → i < 656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_656 : ∀ i, 656 ≤ i → i < 672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_672 : ∀ i, 672 ≤ i → i < 688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_688 : ∀ i, 688 ≤ i → i < 704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_704 : ∀ i, 704 ≤ i → i < 720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_720 : ∀ i, 720 ≤ i → i < 736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_736 : ∀ i, 736 ≤ i → i < 752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_752 : ∀ i, 752 ≤ i → i < 768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_768 : ∀ i, 768 ≤ i → i < 784 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_784 : ∀ i, 784 ≤ i → i < 800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_800 : ∀ i, 800 ≤ i → i < 816 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_816 : ∀ i, 816 ≤ i → i < 832 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_832 : ∀ i, 832 ≤ i → i < 848 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_848 : ∀ i, 848 ≤ i → i < 864 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_864 : ∀ i, 864 ≤ i → i < 880 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_880 : ∀ i, 880 ≤ i → i < 896 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_896 : ∀ i, 896 ≤ i → i < 912 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_912 : ∀ i, 912 ≤ i → i < 928 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_928 : ∀ i, 928 ≤ i → i < 944 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_944 : ∀ i, 944 ≤ i → i < 960 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_960 : ∀ i, 960 ≤ i → i < 976 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_976 : ∀ i, 976 ≤ i → i < 992 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_992 : ∀ i, 992 ≤ i → i < 1008 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1744 : ∀ i, 1744 ≤ i → i < 1750 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 1744 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1750 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304))) (range_split (range_split z7_320 (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416))))) (range_split (range_split (range_split (range_split z7_432 (range_split z7_448 z7_464)) (range_split (range_split z7_480 z7_496) (range_split z7_512 z7_528))) (range_split (range_split z7_544 (range_split z7_560 z7_576)) (range_split (range_split z7_592 z7_608) (range_split z7_624 z7_640)))) (range_split (range_split (range_split z7_656 (range_split z7_672 z7_688)) (range_split (range_split z7_704 z7_720) (range_split z7_736 z7_752))) (range_split (range_split z7_768 (range_split z7_784 z7_800)) (range_split (range_split z7_816 z7_832) (range_split z7_848 z7_864)))))) (range_split (range_split (range_split (range_split (range_split z7_880 (range_split z7_896 z7_912)) (range_split z7_928 (range_split z7_944 z7_960))) (range_split (range_split z7_976 (range_split z7_992 z7_1008)) (range_split (range_split z7_1024 z7_1040) (range_split z7_1056 z7_1072)))) (range_split (range_split (range_split z7_1088 (range_split z7_1104 z7_1120)) (range_split (range_split z7_1136 z7_1152) (range_split z7_1168 z7_1184))) (range_split (range_split z7_1200 (range_split z7_1216 z7_1232)) (range_split (range_split z7_1248 z7_1264) (range_split z7_1280 z7_1296))))) (range_split (range_split (range_split (range_split z7_1312 (range_split z7_1328 z7_1344)) (range_split (range_split z7_1360 z7_1376) (range_split z7_1392 z7_1408))) (range_split (range_split z7_1424 (range_split z7_1440 z7_1456)) (range_split (range_split z7_1472 z7_1488) (range_split z7_1504 z7_1520)))) (range_split (range_split (range_split z7_1536 (range_split z7_1552 z7_1568)) (range_split (range_split z7_1584 z7_1600) (range_split z7_1616 z7_1632))) (range_split (range_split z7_1648 (range_split z7_1664 z7_1680)) (range_split (range_split z7_1696 z7_1712) (range_split z7_1728 z7_1744)))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 48 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : ∀ i, 48 ≤ i → i < 64 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_64 : ∀ i, 64 ≤ i → i < 80 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_80 : ∀ i, 80 ≤ i → i < 96 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : ∀ i, 96 ≤ i → i < 112 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_112 : ∀ i, 112 ≤ i → i < 128 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_128 : ∀ i, 128 ≤ i → i < 144 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_144 : ∀ i, 144 ≤ i → i < 160 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_160 : ∀ i, 160 ≤ i → i < 176 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_176 : ∀ i, 176 ≤ i → i < 192 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_192 : ∀ i, 192 ≤ i → i < 208 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_208 : ∀ i, 208 ≤ i → i < 224 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_224 : ∀ i, 224 ≤ i → i < 240 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_240 : ∀ i, 240 ≤ i → i < 256 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_256 : ∀ i, 256 ≤ i → i < 272 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_272 : ∀ i, 272 ≤ i → i < 288 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_288 : ∀ i, 288 ≤ i → i < 304 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_304 : ∀ i, 304 ≤ i → i < 320 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_320 : ∀ i, 320 ≤ i → i < 336 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_336 : ∀ i, 336 ≤ i → i < 352 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_352 : ∀ i, 352 ≤ i → i < 368 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_368 : ∀ i, 368 ≤ i → i < 384 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_384 : ∀ i, 384 ≤ i → i < 400 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_400 : ∀ i, 400 ≤ i → i < 416 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_416 : ∀ i, 416 ≤ i → i < 432 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_432 : ∀ i, 432 ≤ i → i < 448 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_448 : ∀ i, 448 ≤ i → i < 464 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_464 : ∀ i, 464 ≤ i → i < 480 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_480 : ∀ i, 480 ≤ i → i < 496 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_496 : ∀ i, 496 ≤ i → i < 512 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_512 : ∀ i, 512 ≤ i → i < 528 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_528 : ∀ i, 528 ≤ i → i < 544 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_544 : ∀ i, 544 ≤ i → i < 560 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_560 : ∀ i, 560 ≤ i → i < 576 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_576 : ∀ i, 576 ≤ i → i < 592 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_592 : ∀ i, 592 ≤ i → i < 608 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_608 : ∀ i, 608 ≤ i → i < 624 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_624 : ∀ i, 624 ≤ i → i < 640 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_640 : ∀ i, 640 ≤ i → i < 656 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_656 : ∀ i, 656 ≤ i → i < 672 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_672 : ∀ i, 672 ≤ i → i < 688 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_688 : ∀ i, 688 ≤ i → i < 704 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_704 : ∀ i, 704 ≤ i → i < 720 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_720 : ∀ i, 720 ≤ i → i < 736 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_736 : ∀ i, 736 ≤ i → i < 745 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 9 736 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 745 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 (range_split z8_192 z8_208)) (range_split z8_224 (range_split z8_240 z8_256))) (range_split (range_split z8_272 (range_split z8_288 z8_304)) (range_split z8_320 (range_split z8_336 z8_352))))) (range_split (range_split (range_split (range_split z8_368 (range_split z8_384 z8_400)) (range_split z8_416 (range_split z8_432 z8_448))) (range_split (range_split z8_464 (range_split z8_480 z8_496)) (range_split z8_512 (range_split z8_528 z8_544)))) (range_split (range_split (range_split z8_560 (range_split z8_576 z8_592)) (range_split z8_608 (range_split z8_624 z8_640))) (range_split (range_split z8_656 (range_split z8_672 z8_688)) (range_split z8_704 (range_split z8_720 z8_736))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 41 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 9 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 41 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
  · exact fun i hi => z10 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_127 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 6 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_127 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_127 roots_127 goal_127 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_127 goal_127 := by
    have h0 : isConstB dom_127 goal_127 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_127

theorem low_127 : Lower dom_127 roots_127 goal_127 11 := S_127.noCircuit

def target (x : Fin 7 → Bool) : Bool := (6975191608884111565099290026586374015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [8, 11]⟩, ⟨.and, [9, 4]⟩, ⟨.and, [13, 2]⟩, ⟨.or, [0, 14]⟩, ⟨.and, [12, 15]⟩, ⟨.not, [16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, dom_127.testBit r.val = true →
    roots_127.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_127.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_127, Avail mask256 roots_127 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_127 hfan 0 roots_127 roots_127 rfl hsup0
  set out := (execN C.gates roots_127).getD C.output 0
  have hout : out &&& dom_127 = goal_127 &&& dom_127 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_127.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 128 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_127 < 2 ^ 128)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_127 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_127).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_127)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_127).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_127 &&& mask256 = dom_127 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_127 = goal_127 &&& dom_127 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63, hout]
  have hncT : ¬ IsConst dom_127 goal_127 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_127 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_127 roots_127 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_127 roots_127 0 roots_127 from rfl) hwsD
  have hL := low_127 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_97285__k11_aux

theorem PEqualNP.Outside.V_meta_97285__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (6975191608884111565099290026586374015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (6975191608884111565099290026586374015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_97285__k11_aux.upper, PEqualNP.Outside.V_meta_97285__k11_aux.lower⟩
