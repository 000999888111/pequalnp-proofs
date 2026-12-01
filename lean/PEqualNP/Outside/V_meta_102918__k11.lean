import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_102918__k11_aux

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

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffff88000000ee00000000000000ffffffff88000000ee00000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffffff0f00000aa00000000000000fffffffff0f00000aa00000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffff0f00000cc00000000000000fffffffff0f00000cc00000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffff8f00000ee00000000000000fffffffff8f00000ee00000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_123
def pairsG : List (Nat × Nat) := [(25, 57), (26, 58), (27, 59), (27, 91), (32, 96), (33, 97), (34, 98), (35, 99), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (48, 112), (49, 57), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (56, 57), (56, 58), (56, 120), (64, 96), (65, 97), (66, 98), (67, 99), (72, 104), (73, 105), (74, 106), (75, 91), (75, 107), (80, 112), (81, 113), (82, 114), (83, 91), (83, 115), (88, 120), (89, 91), (89, 121), (90, 91), (90, 122)]
def r1sG : List Nat := [25, 26, 27, 27, 32, 33, 34, 35, 40, 41, 41, 42, 42, 43, 43, 48, 49, 49, 50, 50, 51, 51, 56, 56, 56, 64, 65, 66, 67, 72, 73, 74, 75, 75, 80, 81, 82, 83, 83, 88, 89, 89, 90, 90]
def r2sG : List Nat := [57, 58, 59, 91, 96, 97, 98, 99, 104, 57, 105, 58, 106, 59, 107, 112, 57, 113, 58, 114, 59, 115, 57, 58, 120, 96, 97, 98, 99, 104, 105, 106, 91, 107, 112, 113, 114, 91, 115, 120, 91, 121, 91, 122]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [82648514640224]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf224e3d8
  | 6, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000f0f00000f0f00000f0f0000f000f000f000f000f000f000f000f00f0f0f0f000000000f0f0f0f00000000f0000000f0000000f0000000f000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ca0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f0f0f0f0f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x26a886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc01ff800ff83e1c07f0f00001fffff0f8001c0000fc73983c78ce36b543366adffffe000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffd01ffaa0ffa3e1d57f0fadefffffff7fa101d52a0fd7398bc78ce76b547366adfffff2ad5f8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 7 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_123 == dom_123) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_123 goal_123 := by
    have h0 : isConstB dom_123 goal_123 = false := by decide +kernel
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

end S_123

theorem low_123 : Lower dom_123 roots_123 goal_123 7 := S_123.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(20, 84), (21, 85), (25, 57), (28, 92), (29, 61), (29, 93), (32, 96), (33, 97), (36, 100), (37, 101), (40, 104), (41, 57), (41, 105), (44, 108), (45, 61), (45, 109), (48, 112), (49, 57), (49, 113), (52, 116), (53, 61), (53, 117), (56, 57), (56, 120), (60, 61), (60, 124), (64, 96), (65, 97), (68, 84), (68, 100), (69, 85), (69, 101), (72, 104), (73, 105), (76, 92), (76, 108), (77, 93), (77, 109), (80, 84), (80, 112), (81, 85), (81, 113), (88, 92), (88, 120), (89, 93), (89, 121)]
def r1sG : List Nat := [20, 21, 25, 28, 29, 29, 32, 33, 36, 37, 40, 41, 41, 44, 45, 45, 48, 49, 49, 52, 53, 53, 56, 56, 60, 60, 64, 65, 68, 68, 69, 69, 72, 73, 76, 76, 77, 77, 80, 80, 81, 81, 88, 88, 89, 89]
def r2sG : List Nat := [84, 85, 57, 92, 61, 93, 96, 97, 100, 101, 104, 57, 105, 108, 61, 109, 112, 57, 113, 116, 61, 117, 57, 120, 61, 124, 96, 97, 84, 100, 85, 101, 104, 105, 92, 108, 93, 109, 84, 112, 85, 113, 92, 120, 93, 121]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [84856159163488, 84787708125268, 49603874676793]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x71b4b8c9
  | 6, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x330033003300330033003300330033008888888888888888888888888888888b3333333000000003333333300000000cccc0000cccc0000cccc0000cccc00030303030303030303030303030303030880088008800880088008800880088033333333333333330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x23ca86
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3c3f03c0fc3ccccb20db6ad800003ffffc0ff000ffc00fc03cf338e33bc0c8000360d3ffffc000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3c3f03d2fc3ccccb25db6adaaabafffffd4ff514ffd20fd57cf338e33bc0c8054b60d3ffffeadb7eb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 7 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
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

def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 7 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 7 := S_125.noCircuit

def isoMv_126 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_126 : Lower dom_126 roots_126 goal_126 7 :=
  lower_iso isoMv_126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125

namespace S_127
def pairsG : List (Nat × Nat) := [(20, 84), (21, 85), (22, 86), (23, 87), (25, 57), (26, 58), (27, 59), (27, 91), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (32, 96), (33, 97), (34, 98), (35, 99), (36, 100), (37, 101), (38, 102), (39, 103), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 112), (49, 57), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 57), (56, 58), (56, 120), (60, 61), (60, 62), (60, 124), (64, 96), (65, 97), (66, 98), (67, 99), (68, 84), (68, 100), (69, 85), (69, 101), (70, 86), (70, 102), (71, 87), (71, 103), (72, 104), (73, 105), (74, 106), (75, 91), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 84), (80, 112), (81, 85), (81, 113), (82, 86), (82, 114), (83, 87), (83, 91), (83, 115), (88, 92), (88, 120), (89, 91), (89, 93), (89, 121), (90, 91), (90, 94), (90, 122)]
def r1sG : List Nat := [20, 21, 22, 23, 25, 26, 27, 27, 28, 29, 29, 30, 30, 31, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 41, 42, 42, 43, 43, 44, 45, 45, 46, 46, 47, 47, 48, 49, 49, 50, 50, 51, 51, 52, 53, 53, 54, 54, 55, 55, 56, 56, 56, 60, 60, 60, 64, 65, 66, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 73, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 82, 82, 83, 83, 83, 88, 88, 89, 89, 89, 90, 90, 90]
def r2sG : List Nat := [84, 85, 86, 87, 57, 58, 59, 91, 92, 61, 93, 62, 94, 63, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 57, 105, 58, 106, 59, 107, 108, 61, 109, 62, 110, 63, 111, 112, 57, 113, 58, 114, 59, 115, 116, 61, 117, 62, 118, 63, 119, 57, 58, 120, 61, 62, 124, 96, 97, 98, 99, 84, 100, 85, 101, 86, 102, 87, 103, 104, 105, 106, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111, 84, 112, 85, 113, 86, 114, 87, 91, 115, 92, 120, 91, 93, 121, 91, 94, 122]
def mpG : Nat := 0x7ffffffffffffffffffffffff
def pool6G : List Nat := [99339309037915, 87063805908064, 91376288620635, 99159240892474, 87098434348116, 61690131200569, 66105340803386, 97990689316955, 60607682011194, 99090200879195, 91393535595611, 51811521947705, 85959982601312, 87063807801954, 60607682011193, 86995354869844, 98042549395513, 45462753007200, 87063807736161]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 3
  | 5 => 54
  | 6 => 683
  | 7 => 2123
  | 8 => 1017
  | 9 => 51
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe6898c748e3cab3c0995702f
  | 5, 0 => 0xfa92c2d8fa42365aeb1af364e5d608f3dea01a44ddeedf4eddd59497dd18f357d7c8fd0bc6f20a31c38786bcc2335c4bc0daef5ac09a0a85b0f10cf0ab0a51e7aa371e6ea95678b1a6cae161a473fb0ba2699c9a9eec275f98a67f4591363d9286e7fea2835175577ea1233379a5c89e6e7912f76d819cd56570ff5f6392bf666361b31d60baa0235f8826e55e13c6245abc30ad512c5ccb4afa785e4a524e55470ed0fb466a15b544e9d855402d78ba3cdc93453a9e20c03564b48322c94e841d8b795c1824e7710e420f3809828a36075614920349f067
  | 6, 0 => 0xcf5cb980c80f4970c04c1040b39fd0f0b2cbf290afd6ddb0aa64aaa0a54435d0a2f024c09d210e409be91b709a901a9098f0ad0096cf35608927e7908842f720808b1a80743aceb0734189b07035de806e46e1a06d736830666d2ad0663747906589d08061c0de105e6434705e2fa9d0568e1cb0549c06c04ff16db04eb2c5504becb9e04b83f8c047c4d10045512860446076f044494c204426fbe043cf31b04164b0103eb20ac03e58d2e03555a6c02fa64f702eacc62024d935302132b2d0208112301ff12b401c6b55201b1e6520191eb2e0147340001294fc500f9e27700bef65100ab9fdb0094a7b9006cd9e60068a865003fdc5800105a0d00081f56
  | 6, 1 => 0x1d8b795c1d71a1c71d568b9d1cf448401c9e73591c1f2cb61bc41e6c1b8895391b7000191abdf1a71aa249d41a802e091a3c22a31a12e4fc198537a6195996b6194644c41922771518b5fc0717f6bf5a17d72e37177d525a175326cb174a0c901714389d1700970716e0b8ec16dca76416971bcb1616782e15af77cc15af0a0315a2072c1593f7381540e34014d2720114bef4de1476ceed146de57c143cd91713d034a813c775f012f62ab6129a21711289535a125e925711fc9cac11fb253c11cc76e7117be1b211545e8b114630c810ee93a110b068dc1063bff3103b7541100e58180fb737750f9181cd0f16fb550e3b57f50dffe04f0db140450d61ffb0
  | 6, 2 => 0x3174a6de316ce951316a3b4e30c9565630bc59a82f71d9be2e344c082e1c03dc2df728ae2c6866752c2e1dd52c0753bf2bdc3efe2b5d47582b2527b92a55086c2a0271b729ca7a2a28fb1d4c28b94bd328afdb87288b59892841108f280315b127ee10e527e4ce1e279cb6dc274689bc26ebbd4a26d8908426ba059f26b1db30265faba32642ee29261ee78225f1307425eb4ac925d76b17259541ba253dbb2424d2b392232d7dfd23013fdf22c79ef82296e125227341822255132221fe232b21ecd5af2180cd6b212b1e6e20e0b26120a51c4e2095f677208f9aec20083ef41f8dc9211f45fbb01f05c2681e69c2a71e68a9011e2bd6b41df7cf5a1de15240
  | 6, 3 => 0x437e9ba6434dddd3430bc7b94305c29442baafa442a4b2b942717ccc4268dc2541f8eb4d40eac2d34084771e3ffcf85e3ff0a4a23fdffb1e3fdb01df3f9015443f0b90a63e7c43e13e5f4f073dc8c2183dbe5cb23d6d9c853d5c99593d3e488a3d2ad4bf3cc953333ca60a5a3c8a1c6a3b8efd9d3b7b9ec83b690aea3b5e89383b5d79c23b4c30213b49e89c3b1de5333b1a818c3aa3ae203a9f7a4a39d1f29139524f8d395118f33943fd5c38bcf81c385faf29380dcb7f380da3c337eba0b1377761ad3701c371367ae74d366fd6a23487315634722c9b34660d3d343574fc340d728533e5e0d133aa2da532836c81322fb6c43204b7d63194afc031796a63
  | 6, 4 => 0x56500f7655b958935521e0c155209c9654d22ffd54b55d50546cde8454320ca6540329cf5402bfee53af8e67537257b1532bad1f52d2be7d529e7f4c5268731e522f309251814a88517fe7f5514e6ec251291b5e50c7977c5083ac375016bfae5016a4144ffc6e7e4fc08e324f7313a14f5336bb4eb2152b4d9787324d94b7174d76b2074d6f88404ce7c78c4cc88b5f4c9379434c8d0e4b4c489f864c0251464bbc4c894b6013fd4aceb9e14a9bab1e4a95909c4a722e714a4150294a219f004a0e9b4f48e7f280489187fb47f958554771024d473dd5be46fd14e246f2d3d246f2ac1646d9b8fa465ddf7345939d694572519d44170277440cee3443fb3d23
  | 6, 5 => 0x6f930b7c6f1c74b16ec567116eadc2756d987fa46d9857e86d4b4c176d040aab6cc2f61f6c1c41526b5b43a669d840196971531b696f94b167d056d0677234e0676c8547670b124d66ebb79b665627c0654cc01e650d1618636f426063679c5f62e05395628b6c5f61771cac60a975a860936f135ecfbd395eb9387c5e76bf3c5e6c85cb5e5b84b95e0cd01e5dcf7bb75d3febd55d3d6f455ceddcad5cb45a425c9d7da85c7a3dcb5c7a160f5c56cfc95c22d6205c1d94ba5becfe4e5b7ed7c45accce5b5a74628d59bfba9c59a66a3f5994bf09594311d4591270ca58c88f83586dbd8b57f1ac9857c8f3bb57a99a135788cf0856f498c256d43a3656654e8f
  | 6, 6 => 0x870dc88b85ba72288519331584b739fd84a25f6383b2dc1082baeda58275ae2980a79a67805a8623805323597fb7fcaa7f54d1e87f24c8b47efe8c727dde96fc7db52e6f7d8a4aed7d70b6087d313a797d3112bd7cde9c7a7cdd94a77c542bf47c488ad87c1d93cf7bae506b7ba0de367b5e8ff67b1bcfc37b0b05c97b002f127ad42a1779f22cdb79c0850c79be36c9799b9cfb792f912b78f23259789afcba783691157769aa84772f65a276bb3dac76b2c356764fcf48764bdec476237e6e75b53dd8757427f1756cf26374bdce9074442a6e742dc26974136c9b72fee9d372c659357236e4a3719ebb4f7183a3307106f45371013b7670c287267009635a
  | 6, 7 => 0xa16a2909a1267f1ea10270a5a0f56e5da0b1d719a0620fc69e6590489c33501d9be9def69b768f059b6b60c99a94ac4e99855f439920b3909874456f984c1bd19825a99097ec637e9784add5968d292895eb191695d35e0f959aff4495465dd09515b30c94f379a49476ea13935909129358e15692ed9aae915c244d9158fddb91363d929108ebf790635dc98f9cb5398f9c8d7d8f64bf238f1aa15a8e7adbc78d6c38678cf978fa8ce709b18ce4c3ee8cdb9e198bef15d38b72df238b3a1f988ae265258a9f9c2b8a3b499b8a36234e899973838989e851890e09fe89079cb288b28cb58879a079882dbbd88829318e87d42f4c874c89d38725375c87171e7a
  | 6, 8 => 0xbd555b12bbdce0babbc4f864bb431585bb2ccb9bba1a5619ba0d62a4b9f81189b96108cfb91b2828b8eec056b8108bd7b7ede1d0b7dbe626b7a18527b795d588b72f34bfb6f35afdb5c54178b4c423b5b4601cf3b37d4853b22638ffb21a17efb0547f99b04f315caed6d680aecf72a0aea17ebfae7f9703ae25845cae22a680ae1693e8adf6c941adf6a185ad9ee7dbacf3c5caac661f1eac5284bdac0b3de5a9e0fc64a8b1c270a7aedb59a79a13fba74ea5ffa725475ea6ff2d2ba6dd31a3a633f4e5a54ddceda54c0bafa52bb261a4a8b567a48381f9a3f63a9ba355d2d1a33c3520a2bbe303a1fcf778a1d30c39a1d14095a1c28151a19c0e58a16d0681
  | 6, 9 => 0xdf659fe3df4548b4ddb95492dd418858dce73d50dccc12b5dafb4095daef20b9daeef144da5dc0bcd8746a21d8733751d7c5639fd5dd5e82d5c8eb77d3bacb1ed35efa30d2466a5dd12d4ba0d0ced049d0bda003d09992a9cfdf8adbcc4f7673cb36d258cab14746ca7bb90bca549a3bca132439c9b94259c9439cb4c93cede5c85693b8c844d369c8382a7ac6f78261c66596aac5dab71bc5d69b55c5cf0c20c5482702c4a995ebc4486132c42953a1c3390253c32bff4ec1ed8917c1d316b4c18e893ec179a1d2c11ed75ac001035dbffebfb6bfd7d315bfa6657abf5f408abf5b3aeebf4ff015bf446e33bf3a8c08bf191d62bf15ddd9bf089801bd5faf15
  | 6, 10 => 0xffe69913ffd4b84cfe723852fe2a6ed9fc607739fc30d252fb607e37fb175b45fac1facdf92d4079f9227164f8f912c3f8342c27f73d86e9f71fd714f5d78a13f5a7297cf5100085f490ecd5f2fa4a83f0b0f64aeea976f8edfee4a9edc4f59debd2336feb90175ceb10593eead72c7be9eb07f3e839ab62e82e60ade7ac0757e731e634e704dad0e68d9803e639d85ee4b40e1be38078dce3728ea7e2f4c0f1e27f8fbee08ecfc3e08beae8
  | 7, 0 => 0x5ea760e05b0d54a059368410568e1cb05566afd0549c2720502542e04efe59204ef222904c274a204b758f4049854cd045e1ce0045ad59204359a74042d1db2041491590406ef9303d7999b03ab2eb5037b898703652a72034829b80342b742031333420313303702ff5ee202fb6c3202f6ee5302d6b59702c3a51a0298add002862a7702608f56025be685024a68570239dd2002308880022e5fef02287e6b0209e4530205049601d9bbc601c8edaf01c7c30c01c1d4af01c0a2e701adefc0019d61e401701e9d016eee09016d22d9015a83ea01452fa9010d376b010c7b6f01092b88010903cc0104198300e3454100bd3370006f46740026efe00013caee
  | 7, 1 => 0xa6cb8d80a5779500a4866b60a448bfe0a43a2c80a35e04f0a2be9900a1983df0a16b86a0a15f3e709f56c9e09c6d57d09c3bd8709c3526309c07b2c09ab03ee09a901a9098f4acd09892a5e0959526e0947328e09380fd408ff05a508eebe4f08c240fe08b4d95c08b20ca80894db8b0891d3ec08756717086f3aa90861fe1d085c46f50858b50d0854b3340840079e081f8119081f7bf40802870e07f001d107dca6b807c502a807b3f6a50779763807720a17076ca8b5073dcaa5072f7f9a0703f3cf06f497cd06eb86ba06eb5efe06ea8bbd06e6a5af06cb4f9006931115068504fc06702c4b066f95b706477c68062a64c9061aca100605157705f64e74
  | 7, 2 => 0x10f75cf310e7060f10d0e74110c2f5051090d49310856c471063ffc6105286ac0fc744db0fc21ad20fa5401f0f544ec70f3ec5f50f2f0bd20f2360c70f1efc4f0edb07d10e977a600e7fe8620e6fa2b50e68cf550e3a65150e34febe0e204cb00e150fb00e05841f0de6ddd30dcd9cad0d9699ce0d4560cf0d3d0a420d3044cc0d1cb5990d16ba5e0d14a2fc0cd582ae0cb1462a0ca67d530c6a32600c4ff4620c4aed7e0c451f2e0c3bfefa0c3a54940c33e2950c0893570bda75390bb2e3920bb16cc90b840eb90b802fe30b5e74380b57091d0b4e86960b4694160b37ca880b2a34c60ae8e80a0ae101ee0adefb450a91bd830a899ff40a8559900a6e173a
  | 7, 3 => 0x16d5794f16ba2c22166030cc165ad6cc163044fe160187df15efc27f15e7beba15e1007b15cb22d615c9631715a2072c1586ebcc15670eae1566e6f2154ba2b4152a79fa14e9bf2214cf928c14a557e014a271321499daaf1471dec9146ac20b145506421443a93314019ef313db80c413d651bc13d5607813cca60e13b644a213aface313a6942613a5768b137d159a133811941335302c130fd46b1302902812dfbd1b12d65d8612cdc20112ba362a12a578e8126ee6ee1268faa0125b67c512373fbc122b43041217d218120d0f3e11dd249b11af082f119c0cd81172dfe0116af14111523d8b113ef7131129b4bb112796b7111164b51100ace410ffcc9c
  | 7, 4 => 0x1c546d421c4c0ebc1c402d061c1b4f211c135e181c035abf1bf5e1041bd7173a1bbca6341bb75dc71baa94c31b77b3c31b71347e1b6db82a1b5a390f1b5765041b56186d1b265ac11b2429571b1e071b1ae869901ae00c811ad32a771aa030a61a95aa831a8af6b41a82b8fc1a66aec01a3925dd19f6988819edad7f19ae78c019a4fbc219a3b797197966591935201219011df918ec568a18e4ea4e18c6294d18c2ec0818b7cc67188644d0185e48ea185335d218233b1f1815c0da17f3691517c0edac17b81d93179f56e0178e88c9178610e31784a5ec1776e90c176dceee175808f0174a67d117498e5f1749637517319cfa17219a4d16f9ee2416f4d725
  | 7, 5 => 0x2192358f2174f911216f5119216d20eb21377e6e2109cec120d9d26220d7c66920d44a1520cc784520b904b820ae554020a9d5a320a5f121209fd9b1208e22142086e9f0207ba2a320784d89205f05c3205b4efb2058ebf12052589320437f9c20312733202c29fd2014f6c6200418631ff503dc1fca32a51fb56d7a1fa8382e1f83d1e61f6332001f60509a1f459c611f39f1401f303c131efb0e661ef58d7c1ebb6f221e8d2ca81e89ccb61e6fda161e54eed61e52e8751e4bb9171e42d59d1e26eaf61e164d8a1e106b711df8bd821df2154f1d6f7c091d6a60901ceb37d71cd9d5571cbc460c1caf01861cadccc41ca899fe1c9097a41c8d0fad1c71e488
  | 7, 6 => 0x2763609f275bfc032757c515274f7f6c274e1048274a0dc3274327e3273ffb7f27240e7a271082a326c083d626bde4b6267a268c266ebc6026668a43265d765726360693261f05832619d54a260d67ab25fa37ad25ec2acf25ba81a225b1f571259602d1255e07d72557a55d254d36b02534f6d3252dcab124dbb8c024c9a9bf24c6e28524b64aa324b2ba8124a7126b247d0fd323f9b3f023daaaca23b65b9023b3352e23a2aace2393188b2361a627233bb589231a64bb231151c22303c0fb22fe1ce922ee679722de9fba22d2918722b4177522901f12228314d122776461226e5fe4226acc0822508b89221de1df21fd997521fca9e321f97daf21af3d44
  | 7, 7 => 0x2c6d3d172c6869772c5edd722bf82b272bcb97e82bbc8b712bb254ba2b92fb262b92157d2b895bc02b87e9732b6264c42b57f9062b57d14a2b41ce8e2b40d7532b3be98d2b18875c2b1116772b0e75fe2b00915b2afb4ff52ae907422acd8b622abb391d2aacedf72a9d14172a994cca2a71b0ff2a6230c02a5c92ff2a529f2e2a2d8a8a2a23f4e02a063f6b29ffda8d29ef0c8229e3487529c5d589296c0c4f29624d3a294967cf290bafe229018c1128fb3b4428f9aa7628f4c9af28d519c928c82b4228c747de28a985ec28a5e6ce2899f5ac2891e9e2287bff5628727a44285c4dd9284b8a6b283e33262829122c28182ffd279a9358278b7ca5277ca5ed
  | 7, 8 => 0x32958d9432865e7f328181fc327dfa05327d376f325632be320592b631fa49f931db9e1631cb1f3231b117213194afc0316c6eb5315fcd223154b121313c68f5313229d3311bb38730fe9cc530f8a76830e893b330c1874830be633530bb4465309f5c533096061d307cf70f30672346305d900f303cc2743019f3782fde5ea72fce003c2fc5c9d62f81dc8a2f8046622f712a4e2f5f6fd42f54374e2f4f3ae72f45eb3b2f2ce4cc2ee22eff2ec3067e2e6d20802e36f3962e30869a2e2d98992e1b1a982df7d7e62da842c72d8fa4172d6bd8602d4a41062d0ebfc12cf1b2a32ceadf432cd3970b2cc91d662cc663a72cbc75032c9b14692c9af34c2c8b6635
  | 7, 9 => 0x37b0ead237970a7e3783701d37737a393734ec333718310b36ee023836ea4a6536e058d836c2c61036b8760236ae2358369d1aea367e9fd2366f70bd36652eb0365c1b03364a8554363581d93621d650362166ce3620580035d31eca35d2ac593582d5673580e82b35541c58352c5bc1352a87163506e00b34c0a98034b1ebf2349c32e3348d4e6a348c5d26348bc6743489fd6b347febe2347ab70e3449c6413441319e3422af8e3416267d340361eb33f4f10c33dc524a33c0fafa33b233f733a2557d33a0c5fd338ca33333754981336bcf103352c396334bd9f5334882123347d5dc3315346132f4f68a32f3eeb732d8423c32bdc41632b0d2f132988ce5
  | 7, 10 => 0x3e5784fc3e43a00d3e4151ca3df88bb43df1af803de04a3d3dc8c2183dbcd7213db7b0323daeaf7e3da1925e3d8a41553d76b57e3d6d90453d2edc593cf8c8993cd24bcf3cabcc2d3c97c1f93c799cf33c78725a3c763adf3c7613233bf15eaf3bdd40a63bbfd1513b997b553b8dcaae3b801cbc3b8014423b772aa23b660aed3b41eb9b3af7f12a3ae77a163aa6996f3a82c6233a7aec1c3a7021c33a6e72be3a6dfa2b3a5a8dcf3a5873ea3a3fb75d3a277e923a04e49639b6142539a4a0c9399419c3396d524c395d73d239566fbc39278ce53918c5e2390fc926390a1faa390150a33878e26b386169bc380da3c337ffac0337f398a537ed4d1737b7f2a0
  | 7, 11 => 0x445e0ad84434ab2043d6d2d543a7e3b543a04d08438d9ffd4357b9f7434e2aa4432daa8d4320f68d42cc11f342b07a5d428bfec14286ca78427d6d00427afdc5426d23c9425cbab84234e40242308009422bf5bf421ddd71421a610e41f503d841ee1c4e41dca50e41d6f37d4183e57e41802cd741774a69416c2cd941665d3f4160afa84128b8584119e2ab41108cbc4108e50440f0e39e40e77b5b4084771e4080d43740777f62406c6a28406732c94062af3140615e6b4043898640383abf4023f9373ff50f153f66c3a93f565a033f521db63f3f760b3f2e5e1d3f1495483f0ca2f23f0028873ef440913ed3e4373ea0d5ee3e9e3d9f3e9ab4e33e9706b4
  | 7, 12 => 0x4c44d5cc4c37c6724c0ef5b44be9b81f4bdbdfa44b96cca04b5b394b4b4d97c54b36bab54b19bd6e4b0bb0284afb74aa4ae415b54ab6d73b4a8b9c8d4a77870c4a48bd5b4a1e2fb049ddea4d49dd75b749c2e74149b2314149b20cd04982a83a497e448c49680422496638ed48eba98648e36a4a48d1af4748a074f04873e2ea485aadf0484b38dc48471d16483e998a481a5d4d4800f8fb47fa249147bfe5134776b23b472d534d472c79c2471a17ac470492d146f8c92a46f2ac16468e74ce466de16746401453463433174611317c45f008c245c7f05645a7772f4598f8e74594ea5f4592b56e45553f88453e4e0444f1f74244f1bd3d44e89d09446036eb
  | 7, 13 => 0x52ab4345527709a05268731e525990e152286dc151faa84251ea0e2251d4154e51a7b9e0518db77e517d8ba051755fe35149e0dc5132e2df510e3f3a510ba27b510786b550dcb16350d6549e5091884c508fed59507963dd50705f92504582965016bfae50145d9c500b2b294fda814b4fce385c4f9dc3754f9572af4f52bb704f4922014f475a144f3dc68f4f18773d4e8a9fb74e6d26c04e350ad14e2918924e1e257b4e0d03524e062f8e4e04f6154e0283ef4deb8f024dd2f6ac4daf51624d9e9b624d9b1f0e4d974eeb4d745a754d5727714d4ed7674d23f2344d1e74774cdeec904cbfb1264cb0d6d94ca055284c83a5fa4c68bc324c5cf5284c574a4d
  | 7, 14 => 0x586b5a9a5843081a582e95fb581ea6435810bbf357fe302e57df5c5557b3b76857836091577cac46576c1cdb5738a9f5572a366257105f8756d2f67356b3e7e056522feb564e7ebe563cbfc7560b190655eca32755ea166655e5f96d55db901b55cf124055c07f6f55b9589355919f6c55801ac5556811915561a41a5554cc1355440f99551f4622551bf51d54ff352254f180ab54eb3cb654c5c3a154bf42b854aff8ce5497707f54907275547bea585476faa35462dc16545cc9b35410e65d540329cf53fe502253fc49d053f2f23453e2c52953caa52a53b93c0053b74a9a5342b96e5340ee3e533f520a533c509853387eaa5336fdd7530a146a52f646eb
  | 7, 15 => 0x5e0501665dfd2e695df8fecc5ddf72b55dbf7c615d9bce225d8657255d85382e5d5c93365d39c2345d2df83f5d2ad4825d2a089a5d28b6d95d095db55d04cb7e5ca815a85c7a160f5c6f7e7f5c6f06355c45c1fc5c3e47cb5bffbba95bf9ce315bf8e8495be9bf4c5bd404c65bd210fe5bca7e095bb8ca865ba8fc525b8b3dc95b839fc65b70dd165b5bdba75b4f15a35b2f385c5b24f6d95b1afdf35adb56825ac05dc05ab5f5015ab49b4a5a9eb6445a9addfb5a6ac51a5a659f515a5679105a3f1ea55a25d2055a1bef285a0c94ab59dc7d0d59d3124059d13eaa59c978d159b96e7759b0721d5998ce0d59418e1e593c8cc2593c4cb858b6388d58990b0c
  | 7, 16 => 0x667c5d7c665b366566545b96662a61c76627726265f834e665cb6ba365a3f96a6552dd326551ebee653b971b6534f21a6522b22b64e7d4c564e4a61b6451957a63e3c09563d7187c637cb390630aa44262fb621c62edcbef62e8ab4962c3733962b8b0a9627dd0fd6279d8166275014362551a036236c44d620cfb826201f7bd61f799d661f330ba61dfb50661534d43615284dd6107235260fa863460f9d6d760c2b5c860ad96c6606f4e12606b45c56036b916602d75d8600c5bfc5ff672b95fe8db155fbe7b1f5fbd65735f8fe6f15f77a7ea5f57bf115f0410315eab79985ea479365e8fe5905e7a70745e77ec1a5e3190c55e248cf35e21f32a5e087dba
  | 7, 17 => 0x6ea25b2e6e6c0d696e6463096e62e1246e295eb96e0704176dff6f096def1a866dd475796da50fba6d97da976d95e93e6d9299316d3864836cf2899a6c7766d76c3955c36c1d2efc6be308bf6b7f01cc6b72371e6b71051d6b4ae2e26b47c2456b34f9f16acca3e36ac05b686ab70fe66a7ae5b86a7750716a5d6d8d6a5568536a246d9a6a09992e69d17f0b699a39c269944ca76991849b69837526692ad35568fe19c468fdd11e68f996fa68e44eaa68d99ab168c8a28a68825b34687ef32c68493ead68195819681828b06811d69167dfa94067cdcc3e67ae4f0f677f8e6c676907366762ef05673f4c28671245e8670364cb66fc8cd366e391a5669befb8
  | 7, 18 => 0x75ae762f75a999bc759330d2758df98c753cd87c7516bf6674d11cd374a65cec7487c7777480cfe8746f70fc746eb0957415c86473dba2437395e601736600f473528da17321822a73196ec27318b3507316891972fee9d372f1848772dac8d272cc7d5d72bd88f7728ec54f7279e442725d1312722a6edb7228215c7200dd8a71f0a60171e9d2a171be836371be608671bb686171b5487e719ebb4f716ac3be715faa2e715f0c547131f8f070ec57cc70dab2b370b14818709007b3708e35dd70607915705a60a2703d20ac702138a76fe36aab6fe18a426fe02be06fcc1afd6fc74e8e6f0d31046ee49ddb6edfc3786ed9ebf36ed11ed66ec677196ea37a07
  | 7, 19 => 0x7c21d5bc7c049b887be6350a7bdf4c367bc7bc8f7bb24fc07b92d5907b7c66037b6994847b4e4f277b4e07a07b205a2c7b1bcfc37ada59fa7ac958e87ab94d377a9af9cf7a94adbc7a5f2dfc7a4fcabb7a43d3547a2ce2f87a0183e7799058d5796f7775796d353b796742d679473eb67929a6147911f3f078dfec1578d5a2f178d0f04778c5c47778c5b32378c4a3f878bfb35978a679a9786ac26e783dceec7818316777f2e21577e1331077cc8da47791050e77808246776d562d775bb92977475998772f65a27713c9a176f2570576e76e2a76e33a8b76cf6a3a769aab27768628ac7658443676547652764a4c7b76497d33761b003275cef48f75b65fd3
  | 7, 20 => 0x83b3d10983abaf398395fa128391d15a836a643883631c42836042e583134f6282f8a7a782d8d87082af60f18275ae298266625e82649a208250c27481e2ca1681d8761381ab1ba081a81155816145a2815e45788142ead8812ad0cf80d89b0680c31ec9809a22398096d1e3804fcc118040ebe57f9565377f708b5d7f570ff07f4cf4837f24c8b47f0d5c5f7f05c65f7ec36c387ebd748f7eb5b3787eaf71887e87909e7e3cba347e3c34dc7e30875c7e2c17d27e0913087df9b7d87de9c7417dd0fff87dadb6747d7f39fa7d71db577d58310d7d53acf77d3112bd7d2b15527d2177ed7d033f977d0061bb7cd6b4a87cd4847c7c93a6d87c9094a27c24a028
  | 7, 21 => 0x89f3052f89d827e989cb420389c1a6978956a05b895177728949df0988f0527d88dc4f8288db1f0e88b0944588718ff1884a06e7880cee86880affe8880948ff87f8a54687ef607b87c5dd0987bc1b0787af6dbb879154e7877ae398875cc5a7875bae168754db4c873df436872c744a86e9adc286cc72ee86c239008698f62586916997868e9052868b433b8687d549867f2035867a5c8e8676cf7186721e10865fa30686543c5d8647bd1d8645f25585fcbcd385ad787d857a9b808576284f8550838c8505c93884c913ff84a25f638496e31e848f9194847892e484554d618429fe238429807b8406884283fe0d7283f8cc0c83e2b03383bdb7d783bda709
  | 7, 22 => 0x91c827d09181ae30917a4b4e916844c6912d0121912ca47d9113a2ba9110daea90faa97290779954901c17b58ffa59268ff1716e8fc62ac88f9cb5398f9c8d7d8f4c2bd98ef38f198eef412e8eea1bbb8ed7b53c8ec1da9f8ea617348e8f31768e7adc4b8e51afca8e2367cb8dbd8f4f8d8eda678d4523778d44168d8d38fc838d32f1478d31ab898d2a907c8d1b7e4b8cd964bb8cbe77118cbb457b8cafb00e8c7cc56f8c492e8e8c4661908c2acdd78c2801cb8c0fcc978c0003358bea85a18be6761c8bd8affb8bd3b9018b7186288b4ec28a8b41456d8b411db18b333b408b313f378b245c928aa4cf7d8a4cadd08a3a558d8a3541e58a344baf89fc1541
  | 7, 23 => 0x9995b958999572f6998c3f8999686414995eda82993a63059921bf1c991a769d98ede31198d765599886f9ef987a64f99841accc981f8bc497ad9c0c979656a2973910e497248a2996ec295d96c9855e96c8486896a41741968a13cd966c1a70966ae86f966adc71966738579631d63d962e593b9621f42295f6876295d7360a957ed42b95738f3a954e69d1953d68bf9537d78c9537cc969515b30c9506cb2f94cd206b94bff63094750ca294640375946084ed9450edb193da54a1939290c4937bc7e4934564309334d6a19303171f92cbdb9a92a543ce928210369275fb82926ace639267466c926503fb92562fbc9248a4349247986191e919b991d10b01
  | 7, 24 => 0xa180e481a16d31e5a147638ea0fb21b0a0dff563a0c97d86a05aed1ea007c1499ffc2c029fc1b3f69f7e5b969f4636889f0120089ef5ef599ef5815a9eb6d24c9e88e1079e5b78069e5494c79e18a1319e0b91d79dede79d9dec55739dbfc3e49d8b78239d8adec59d833d0d9d80c7c49d68ba619d65316d9d56dcac9d1992669cf785229cda5ec39cbc98229ca0039b9c8253ef9c5f67f29c542b6c9bd8a1b89bd756da9bab27c59b9549589b7d68289b6c60a19b3c58519b196dfa9b0e5f319b0d9c679af5a81a9adddd159a9a9c9d9a94ac4e9a9081629a8eaf199a5d01ff9a552cae9a53094c9a1ae87b99ffa31e99ed0e1c99c3a88c99be672699a96ef6
  | 7, 25 => 0xa999d69aa98b533fa9713cbba93de178a92d13a9a91b56bda8f88e46a8b36feaa8a6c1d8a89574a1a88a8f0ba872fa8ea82e5aaba7c9973aa7a34756a7a2c918a79333fca7803ad8a7501816a7361ce3a71f7285a711bd3ba6d8d384a6d67604a699e0a7a6935b48a66ecf14a638dc61a616e4bfa5bae45ca5b70c88a5aa0983a5a74b17a543d05ca52e01a8a50c4a0fa4dddfcfa4d9f0aca4d55030a4cde5cda49337c9a447573fa443ff5ca423c22aa401d783a3d3bf86a357bc29a2ed63c6a2d4b0bba2d128c4a2af6169a284122ba2754b28a26ac3ada23c6f93a235a56da21bb82fa1d567b1a1d039e3a1cdfa4aa1c4a359a1bba7cca1b2eee7a1996e1b
  | 7, 26 => 0xb42c08acb41b8889b40f1e9bb4098ec8b3a34628b32718a8b30c7f63b2df2d80b2de4f3db29ae7e9b2754e97b26f6bf1b2115aa0b1e2dbb3b1d7143db1c24a7fb1bc9bb0b173d989b0f7444bb0b93c27b091e1dab070b436b0554e70b03607c1afddf874af9c5338af7d8e39af78d74daf750a15af5c0aa0af24759caee0abfdaec80526ae102c1dadf6a185adc0bf04ad0468fbacabc3d2ac9d4b7eac9565f9ac942925ac6c3c32ac65e7a8ac5bd2c7abb50135ab915a7fab8d39dcab6b9f0dab443c5aab392a54ab2b35feab155983aafa63baaaf7b587aae116caaa9420a4aa886d96aa858678aa32c403aa1b9e79a9f31830a9e134e3a9bd06d0a99b31b9
  | 7, 27 => 0xc0a69ce5c05b6139c04ec98ac03e47a5bfd91259bf6ba5fcbf6b2baebf5f408abf2e94b3bf198673bf0c4115be642babbe4758f3be3befbebe3316a8bdd7fd38bdc78934bdb05b7abda6d551bd58cf16bc53f60abc346a2ebc2492bebc1a0e58bc003497bbfa41b6bb34bab4bb3418a8bad1e529bace1b3bba7e2584ba2a447dba1a5619ba0ae387b9e95d44b9af67a0b9a207dcb94cd0e8b9375b9fb89a4bd5b874fc83b85cbcd7b84bc6d0b84b57f0b846c6edb78e6097b780820cb777c4cfb75f0935b72c1aa2b6d3c395b6d0dfbbb6c11026b68e32b8b67b7475b5f12616b5e07078b5a4d64fb59fa9bab530286ab4dfba77b4d2b738b4b13997b49bca52
  | 7, 28 => 0xcb159846ca3f92b3c9ebfcccc9e74de4c945605bc93dc6ddc929f73cc8df6f7dc8c84686c871f6cbc861f688c83d4718c8382a7ac813aa97c7d6f5bac7adb006c77d6521c764c3e1c731dc37c71ad989c6b2796bc68f7498c67ed741c66150c4c64ed093c639282cc5fd5b5ec5f8d7a5c5a0e8e0c59b4121c58af705c55a2346c5464492c537b917c53154c8c4b8d431c4163a5fc3f53530c3ede37cc3e0e389c3a503cdc3931b8dc3418c63c33afd29c31497b5c2f96f19c2f55353c2c02331c295c503c285137dc27ba007c254dd41c24e5a2fc22dd38ec1ef4465c1e4520dc1c84de9c18604b2c16f202fc1609695c15d3254c0f75b16c0c99b53c0b3ed53
  | 7, 29 => 0xd6037abbd600ba5dd5fe0f03d5d1d8d7d515bb5fd4e71ac7d4c0b5d8d4a27a0dd43ee6d4d43a5276d42dbc0fd4149cced3e17c61d3bef083d39c51fed387fbd7d37a674fd3628d8ed2c617f7d28a48fcd275bea4d23315a7d1d3190cd1534cfad144a0a0d0f9b3c2d0d19668d094f522d07db22ed06fa669d0563805d02cc86ad024ef3bcf5fe9edcf03fb04cf007eb0cefcf6b9ce4da72fce2d735acded8847cdd53e1bcdb84aa7cd413f46cd3d5fe9cd37f8cbcd2dcdf1cd274301cd12cf75ccf30174ccf1fc32ccbd058bccb0237dcc9ce5a2cc88d239cc7f1d10cc5c9d4fcc4a92edcc2a4790cbaeb235cb91f61acb82671bcb64243acb48f4f9cb176c72
  | 7, 30 => 0xe1390b56e10476d7e0e9f8b1e0dd078ce0db54b5e0c2e06ae062fcdbe03e6615dfdd4bbcdfc005fcdfa6d682df7e4a35df6be908df5e5e6edf358e02df0dc7fedf046634deea97d0ded807ddde92ec96de8e167bde5dd1ffde1a2cf5de02e232dde397fcdd4c2fc8dd455094dd18b4c9dc9f5b07dc33cd8bdbebb762dbbbd8b2dba99926db9571fcdb8828b0db83b208db57c61adaa84752da706628da222d67da05f54ed9ec8cf9d9c529f5d969bdaed944bbf7d92f797bd8fdc39bd8b3a6c1d86c86d8d84c0d0fd7ef4a94d78e3d8dd74fbb92d74b9fccd739dc77d72631afd725df11d7244ef1d71d3c72d6cee20ad682427ad64c5e49d63f6ad4d61e9a62
  | 7, 31 => 0xee9f484bee858cb8ee587d50ee573222ee42a838edb5ee6dedb54efbedb1d2a7edaa811feda63b9ded36b700ec8630b2ec84cd3dec1a5c24ebf2933deb9773f1eb600aeeeb477ce2eb10593eeafbe6e4eaf3ab7deab89a10ea86bbddea5ac554ea4dbb54ea15d26be9f35729e9cf2f0be9c8c069e8eb90d0e8bdf12de892bc86e84610d4e734feb3e668c321e603d098e5d3c32de575d4bfe563cd62e528374fe4d3fea7e4cb9d88e49b19a4e485ba91e4802607e4687303e44e0aebe44924d3e3ac5001e36d6b55e358905ce33c102be3006fe2e2ecde1be2a5312be280c325e2446f84e243d4c0e23d0160e20e9720e1ed1569e1e899f6e13de105e13b2f97
  | 7, 32 => 0xfd9c6aa0fd44abd8fd3f6a72fd3b8b21fd0e8beafd0886c5fcf9bf17fcf69d4efc792c06fc5978d2fbc6e395fb3a3182fa873b4ffa7ade33fa6d2ca9fa0eb0fff9f6ba5df9ef8604f928661ef8f912c3f8aa079bf87f3635f874c9fbf85763bff7f60feef7ae3510f76914c4f6f0d14df617cac1f5d73308f5a78aebf54ef452f524fdc5f5100085f4b52652f4a67251f49bd194f4920bdcf48dc47df441931bf43e8f12f3f424f1f3c522d2f39b116df3667e36f3412ecff2fa4a83f273dbfef270447af264f621f2366f09f22eb883f1ee5b8bf1a46b17f0ca90eaf0c94cbff0a4b23ff05f59fff008d9a9ef69df70ef04a3ddeed7c636eed2b9b3eeb3e26f
  | 7, 33 => 0xffcb5020ffa1947eff8e5b83ff26c921ff1cf472fedb5971feb90c99fe8323fafe189a75fe0fb265fdd85e3d
  | 8, 0 => 0xab35a530a944c7d0a7c280e0a7b81a90a79ceff0a6e173a0a39349c0a332f510a1fa6d60a1983df09de22d109b19a350958a75709362f25090539cd08f35af2088e2d480861fe1d07d6e69c07c4f17b07a4118e078c2302076dbcc5074f5184072f7f9a0703f3cf06eb5efe06a7e25c069910f8068a0226068504fc066f95b706313f630542e9eb052a6dd705133d1404c0635404782a1603c5ab72039fa6b5036a1861034fb32f0335e21d030b9f2e02c61e3b029f3d0302794b780225911702211b0c021425eb0207384501dbcf08017be39a0177affb01701e9d012c952501203cb5011ae94c0109c30d00ddf2a300cfb35b0028e6e600274461001a2430
  | 8, 1 => 0x188644d018668b0218275124182316f117e236e617beeb92179e9253168f19c116410bfc15ecdf7b15c9f8f41566e6f21526407d14e4c63814a557e01499daaf1472a59a143b447a13e03d4013d5d67113b9b29913a622901398ef50137f559c136e7e031344524f133beb4813172ba712859ef0127e0843120d0f3e12034bf411f2fca411aa665d11a74fbc1134d98b10fb98ac10cf47f7100ddd37100673930ff72b020fd78a7a0fc3b1df0f597a970f5790440f0eb80d0ebf39420dcb36fc0dc84fe20dadfa5a0d3268a60d1f0d050cf90b1c0ca67d530c96cc030c8c6ab90c773f860c61d3620c5d09e50c51f0e90c3965cf0bfe0a830b907baf0b060931
  | 8, 2 => 0x2617efd52603f20d2592bbe8254a64ef252c39f924c6e28524adcced248ae71724582c842456a3632406283b23d66c0123d4433c23c8f7f1239cfdf32386ef39237cdf7522643afd22628db6224ab55921b113402192b39b211ed87820e76f1520d7c66920d53b2f20d44a1520c162cc209f6777207f55312073dbac20413c611f5f298b1f598dcd1f233dd11f1de2f31f150aab1e7a9e281e52e8751e1e5e521dc4a91f1d6cc1251d29cf891d12c60c1ceb37d71cca14431c8ec7671c4f9d401c4397801c429a3b1bfa5e071b5611741afe2ed51acd78dd1ac0a6871a8e34071a69146e19d9378519cec22119adf713194af0fa191da05119056fde18d249fc
  | 8, 3 => 0x31cf51d531caa44b31b11721316d48f4315b8c3831579351313616a9313229d330f8a76830ef0df930dfb2f830be633530bd7041306723463061e1e0304d10ac2fa0f73f2efa42272ee480802ed6cecf2ecb0af82e4ff8b42e4d59812e1d54c32de250752ddbe40d2d8fa4172d8ab2772d194d4a2d0125432c6412602c54b4db2be60a062b6edaf12b6a57012b61d0852b57d14a2b18875c2ae1f8ba2adb030f2ad6a3842a92cbe42a709c152a4383fa2a23fcd82a134ad929cf964b29c1469029bd37e2299e18fb2993b03c29488055292cd5a028f9aa7628e43b1e28d3e30728d33cda28c93b4a286ba29d27b71d742795f4ba27700177263c19f42629e4ba
  | 8, 4 => 0x3c1a0eb13bef7fd43b860e3b3b772aa23b6409d33b20111c3ae77a163acd677c3ac240543ac0c3fa3ab903833a4ff25939b9f00639b588833958a0f3394fb8b4392c4c5d39278ce53918c5e238fc484438e1339038b598033878e26b386f3fd638334b8d38066d9637db8c59379bce513799a41a3758d8c13740a3f836c21e2336b8da2f36703f8936652eb0366502913621d650360b263135d682b235c8138a352c5bc1351f28e73517af4534f24128346eef69342fa729342ef2dd340a2dc333fa8a6f33c660013380ffa7335439d732f7a62632d3b47832b0d2f13281b02f327bf05332624d2e326090e23242a89b321af5983209bee431f62cad31e4c1ee
  | 8, 5 => 0x490f85aa48ecdfec48c49ed04881287348729a87485d335648262bfc47aeab8247aa86504747e7a847311ff74719203d46f8c92a46f7d7e646a00c7e467d24f3466ebc01465f8381462e36a1460f73274601619d45f2116545c7f056454ab35b451c491b443d19be43a7e3b54328eb01431145a442b3a25d429c681a4273a13c426ce2424210a9cf41f729fd41dca50e41bedf3841a5e61041579f7d4129e34b40bb7374404f1c0b404bf199403c12c63fa2db913f6bf1183f565a033f4c73e93f3c68383f236fb03ed3e4373eb9d19d3eaffdf93ea9d6383e8e344a3e70b6583dd5d1c13d79f0be3d6ce5633d421e443cd658e83c82caf53c5a87423c4fa8a5
  | 8, 6 => 0x59ae26245998ce0d58d9d41758afec9557fe302e57d4acff57897d185759a0dd57273c375709eed656cab36256bc14ea55b5695755802c59555817c9551c322b551bf51d54e7127f5497707f547a381d5459f5dc544945c953fc49d053af9a6d536d36bc52f4ce4052d9dbb352d7e4e8528778155259d3f651b693ab51755fe35146eedb5132e2df508cd7fe5024b8534fd860234fb656414f47666b4f402cf04f3dc68f4f23b3f54f18773d4ef8d9b44ee79c974ea4dd984e0283ef4d8b8bdc4d654bd94d625a1e4d54562f4d4d1ae64d1f0d0a4c976bcf4c197ce34beff0934b8bd0864b7de2204b53c2cf4ad6c4c94a3e124249f9435049e3d24e4982a83a
  | 8, 7 => 0x658d4dec6589e6d0657e3cb1653f8376650d0185649c97a164981988648b31c763edca6b63e0daa363c0dad36388f31c637cf86f632cf89862fdb38362e4a8246256236e619d587e6182ff0961705634615fcb7161437d3a611f4c956119ebcc6067bfc35ffebdc45fe8db155faa0f485f9c88fb5f0070025efb95e65ed814615ec4e5225e9179445e7a70745e6fdd7c5e46c38d5e10b92b5dfdfb1f5d85382e5d5a6afc5d2251fb5d220a4f5cd9d4965ccd19515c84385a5c6d87de5c4f4d0e5c2fe5c95be9bf4c5b9c324c5b75e7395b642e405b104e755b03cc9f5ad63cb15abc8ed05ab1743c5aa50f235a85d80d5a718fc25a659f515a5db14f5a07587a
  | 8, 8 => 0x73effae773d6544573c806ee739aba4d736600f472f0848b728c92bf7261ed79712eded371246430709f29e0709007b3703826c06ffb47d66ff842d26fefbffa6fed42076f08a1796efb5b9c6ecbe70b6e9f6f316e6463096def1a866ddf9bf86ddf391b6dc9ac696db13d6a6d9071996d7021b16ce1db266ccba2d86c9dac1a6c7230226c6fb5386c3fb0cc6c21c35c6c0355d96be59fe46bdfc9916bc50eb06ba28d866b6945db6ab65cf36aad1ab56a08f33d69a020e9698745fb697b9b7e696c7d4d692997356905f1de68cac957687693c667c38335679d2e7c670c27f966b03c9966a00faf668492776633c4bb661c891c65ac0cb865a3f96a65a07173
  | 8, 9 => 0x8040ebe5800163fe7fe33ba27fd0a08c7fb76cb07f4e6f717f4caa8d7f3218677f07cb617e3c34dc7e3282a17e29b6107e29734e7dd906fd7dbe67387cd1c3137bf5a68f7be7163e7be224367b71e4607b6994847b560a617b4f81ea7b4906297b0410d47aa961167a7d51517a72d5957a5260d57a4fcabb79eed83c79e4cdcf799058d5796de2c778e8b0d578bbf1df789c2ad678684b4e781bbe8877f911f87780824677666fac7761408c775fe21d771805597703944876c6f0657665f6b47656ba3b763fb6b1763302ef7610422375ae762f75a338447546e97a7506df3b75001a6b74a65cec749a9120744b2fc67433b9e77432ac4a742490e173f2d574
  | 8, 10 => 0x95b644f09575775e94ba15be93ef512a936e5d7d92e0a5cc926d21cf925f47ca92271bc392251e76913ca0a890f3b9b090bb5efa90af3f8090a7af9c904481bd9016997d90063eec8fd5b8278f9c8d7d8ea617348e51afca8d7d2b808cf5db518cbb457b8ca08ee28c39ef2c8bd8affb8bd5dd3d8b411db18b313f378af104c38abc432d8a80765f8a59084f8a4cadd08a31c075890870db887fc317878f7c00873abcfc873a781286b0ee8f85618e778529b7e684a4eb09848e7339846c584a84554d618429fe23838f11738379858d8335bccb82af41db8269d1828245fc6c823aeeab81a96b4a8166b8128147473580bf2f298096d1e38065600a8059a252
  | 8, 11 => 0xa7a34756a7451c10a707e295a6c36e48a69ea38aa6132c8fa5979a20a5131d6fa50c4a0fa4df6420a4df4548a4dddfcfa4c18116a44f8f04a3d3bf86a34e479da2dc573ea2b5914ca2856c09a22ad984a1227608a11191f4a0cdf1f5a0879d3aa0580e3aa02f27bea01ea3699fdffdca9f7083209e937c8b9e7fde839e57715f9ddc40279d7dd3be9d74f3089d5b548d9c8387569c702a6a9c35912b9b3bcf879b2729919af4a6149ac5a49b9a412a469a24df759a1f04419a1ae87b9980045f99563c299953801d9917c93398ede31198a02c3398183d3a980b9786976cea5a973ed5bb973e1753971b78fa96bfd52d96598bf09631d63d95f6170295beaa36
  | 8, 12 => 0xbb73ec4ebaf6b536bad1e529bac7e909ba7e2584ba6412eab9a197a3b95728e1b91fb8a3b91eec95b917cd8fb91526ddb8a6039ab7f3667ab77b7096b777c4cfb7687b7fb7304f88b6e81122b6d8d75bb6cc9902b6b87180b6ad522db5416367b3a73663b36f1e86b359fd8cb3491b5db3294770b2fefee4b2eae545b2b08fa7b270e6dfb1c7f7b8b1b9b89cb1835a13b12b8a76b0ba412eb08cb4d5afe6373aafb0ccd5aed3962eae9e95c5ae42d19aadeac070adb40031acfa78fdac857047ac0707d9ac040c56abd6dc81aba938e9aba80171aba72f48ab8d39dcab8343f3ab623f55ab155983aa913bfaaa8f5ebaaa83b7faa9167427a8a06769a89c5e09
  | 8, 13 => 0xcfa4cb5dcf7e006acee4c0d7ce88a557cdfdc547cd75390ecd3d5fe9cd2c68a3ccc3229fcc5e2bf6cbf52518cbc2a3a1cb75a411cb64243acb56f0a8cacc134fcaa8a944ca247a61c9ebfcccc95ae30ec9544dabc93813c2c8ddcc02c8382a7ac8056c20c78ef939c74fc98cc749d4ecc6ac745fc5b466f5c5abd254c4c3a943c467ff31c401c7bcc397ce49c35c2706c2f82f95c2e1d632c25b793ec24a4dcbc2054b3fc1e4520dc1c7c6d9c1c2c016c1a17268c174ce48c1162fb5c0b1d38bc01f313fc007f3c7bf6ba5fcbf05185fbe91cc00be9151c1be46a967be137c31bd29a123bcfc50b1bceb6dddbca76cc7bc61b383bc2f8825bbec2fc5bbe65413
  | 8, 14 => 0xe6b6c017e60659a2e5b3348ae57b7d34e548998ee5439b84e4fa4eb6e4ee52bee4c69a9de48b24f7e3db6be9e3006fe2e27ec387e1b418c1e15a8946e152439de06c94e1e02ff8c6dff6d8e6dfdc66f4df7e4a35df632782df333469deea97d0ded08536dec9a6b6de1a2cf5dd836026dcdb46dbdc6d9039dbcd82d2db9cc1d4db9571fcdb1011a3da67937eda3bba91d92f797bd909a4cbd8bf007fd8a058a1d7575791d7244ef1d6d9413cd64c5e49d5d1d8d7d56ac50dd54d50f2d53e2f9dd513ef94d4f48d21d4e71ac7d4289873d35e22d2d303e22ad2ef6187d2ef3c3dd2e7ae7fd220727dd1bae1c4d170931fd14d2c02d134612bd0a58c92cfe6e6c3
  | 8, 15 => 0xffa1947eff8781e4fea82cddfe27bbcafe1aa226fd95197efd3f6a72fd23babefc53be82fbb7c077fba678c4fb8c9ad2faea3f8cfa873b4ff8213c27f80e543ff7e6f7f4f7705476f6ba45b7f6b1a46cf65a6128f617cac1f5fca222f5d284e5f5b7f4c5f5a78aebf589f083f4ea3e47f43ab31cf412b20ef3a764faf2d80fa1f2d76f2bf2301733f22eb883f1b3c92ff0c94cbfef56e089ee9ef714ee573222ee43f5cfee40ed3bebd29a6deb9773f1eb6e52dfea5ac554ea1cb7a9e9f35729e9c11186e98d012ee815afe5e7b46f4be7ab06f8e7a23e5ee7484ecae6ede709e6c9add1
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fdec9a6b6d54d50f2cd3d5fe9cbc2a3a1c9544dabc2f82f95be137c31b777c4cfb2f317faac905a35aa83b7faa31aba40a11191f49222e77090a7af9c904481bd8cbb457b823aeeab7be7163e7b9511f56992b6f763e0daa35c4f4d0e586cdc5d51755fe34d8b8bdc475dbbe84328eb013dd5d1c13d421e4436c21e2331caa44b30be63352efa42272eaf12402a92cbe4227957f71acd78dd19d9378515d5932113753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa000000aa000000aa000000aa000000fffffffff0f00000fffffffff0f00000ff000000cc000000ff00000000000000ffffffffffffffff0000000000000000ff000000ff000000ff00000000000000ccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafffffffff0f000000000000000000000
  | 0, 1 => 0xfffff0f0f0f00000ffff000000000000ff00ff00ff00ff00ff00ff00ff00ff00ffffffffffff00000000000000000000ffff0000ffff0000ffff0000ffff0000cc00cc00cc00cc00cc00cc00cc00cc00aa00aa00aa00aa00aa00aa00aa00aa00fffffffff0f00000ffffffff00000000cc000000cc000000cc000000cc000000
  | 0, 2 => 0xffff0000f0f00000ffff0000f0f00000ffffffff00000000ff00000000000000ffff0000ffff00000000000000000000ffff000000000000ffff000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffffffffffff00000000ff000000ff000000ff000000ff000000ffffffff00000000ffffffff00000000
  | 0, 3 => 0xffffffff00000000ffffffff55555555555555555555555555555555aa888888aa888888aa888888aa888888cccc0000cccc0000cccc0000cccc0000ff00ff00cc00cc00ff00ff0000000000ffffffffccccccccffffffff00000000f0f00000f0f00000f0f00000f0f00000aaaaaaaaaaaaaaaaaa000000aa000000
  | 0, 4 => 0xffffffff000000000000000000000000fffffffff0f00000ffff000000000000ffff0000f0f00000ffff000000000000ff00000000000000ff00000000000000ee000000aa000000ee000000aa000000ee00ee0088008800ee00ee008800880055ffffff55ffffff55ffffff55fffffff0f00000f0f000000000000000000000
  | 0, 5 => 0xf0fffff00000000fffffffffffff0f0f0f0f0f0ffff000000000000ee000000ee000000ee000000ee00000088888888888888888888888888888888fcf0fcf0fcf0fcf0cc00cc00cc00cc00faf0faf0faf0faf0aa00aa00aa00aa000000000000000000ffffffffffffffffffff0000ffff0000ff00000000000000
  | 0, 6 => 0xffff0000aaaa0000ffff000000000000ffff0000ffff0000ffff000000000000cc00c000cc00c000cc00c000cc00c000aa00a000aa00a000aa00a000aa00a000ffffffffffff0000ffffffff00000000fffffffff0f0f0f000000000000000000f0fffff0f0fffff0f0fffff0f0fffffaaaa0000aaaa0000aaaa0000aaaa0000
  | 0, 7 => 0xf0f0f0f0f0f0f0f00000000000000000ffffffff00000000ffff000000000000f0f0f0f0f0f00000f0f0f0f0f0f00000f0f00000f0f00000f0f0000000000000ff00ff00ff00ff00ff00ff000000000000ffffff00ffffff00ffffff00fffffffffffffff0f0f0f0ffffffff00000000fa00fa00fa00fa00aa00aa00aa00aa00
  | 0, 8 => 0x55ff55ff55ff55ff55ff55ff55ff55ff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fcc00cc00cc00cc00cc00cc0000000000aaaaffffaaaaffffaaaaffffaaaaffff0000ffff0000ffff0000ffff0000ffff00000000ffffffffffffffffffffffffffff0000ffff0000ff000000ff000000
  | 0, 9 => 0xf000f000f000f000f000f000f000f0005555ffff5555ffff5555ffff5555ffffee00ee00ee00ee00ee00ee00ee00ee00ffff0000ffff0000ffaa0000ffaa0000ff00ff00ff000000ff00ff00ff000000fffffffff0f0f0f0fff0fff0f0f0f0f0ffffffff00000000ff00ff0000000000f0f00000f0f00000f0000000f0000000
  | 0, 10 => 0xf0f0f0f0f0f00000f0f0f0f000000000cccccccccccccccccccccccc00000000cc00cc00cc00cc00ee00ee00ee00ee00ffff0000f0f00000f0f00000f0f00000fcfcccccf0f00000fcfcccccf0f00000cccccccccccccccccc00cc00cc00cc00cc33cc33cc33cc33cc33cc33cc33cc33fff00000fff00000fff00000fff00000
  | 0, 11 => 0x33333333333333333333333333333333aa008800aa008800aa008800aa008800ff00ff0000000000ff00ff0000000000f0f0f000f0f0f000f0f0f000f0f0f000aaaaaa00aaaaaa00aaaaaa00aaaaaa00fffffffffffff0f00000000000000000ff00aa00ff00aa00ff00aa00ff00aa00f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
  | 0, 12 => 0xffffffff0000ffffffffffff33ff33ff33ff33ff33ff33ff33ff33ffcc00ff00cc00ff00cc00ff00cc00ff00ffffffffff00ff000000000000000000cc88cc88cc88cc88cc88cc88cc88cc88fffffffff0f0f0f0ff00ff00f000f000fff00000fff00000ff000000ff000000ccc0ccc0ccc0ccc0cc00cc00cc00cc00
  | 0, 13 => 0xffffffffffffffffff000000ff000000ff000000ff0000000000000000000000aa00aaaaaa00aaaaaa00aaaaaa00aaaa00ff00ff00ff00ff00ff00ff00ff00ffaaa0aaa0aaa0aaa0aa00aa00aa00aa00ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ffffffffffffffffffff0000ffff0000ff00f000ff00f000ff00f000ff00f000
  | 0, 14 => 0xcccccccccc000000cccccccccc000000cc00cc00cccccccccc00cc00ccccccccf0f0f0f0f0f0f0f0f0f0f0f000000000ffff0000ffff0000eeee0000eeee0000ee00ee00cc00cc00ee00ee00cc00cc00f0f0f0f0f0f000000000000000000000aaaaaa00aaaaaa00aa00aa00aa00aa00ff000000aa000000ff000000aa000000
  | 0, 15 => 0xaaaaaaaaaaaaaaaaaa00aa00aa00aa00f0f0f0f0f0f0f0f0ffffffffffffffffffffffffaaaaaaaaffffffffaaaaaaaaaaaaaaaaaa00aa00aa00aa00aa00aa00ccc0c0c0ccc0c0c0ccc0c0c0ccc0c0c033773377337733773377337733773377aaa00000aaa00000aa000000aa0000000000ffff0000ffff00ffffff00ffffff
  | 1, 0 => 0xffffffffffffff000000000000000000fff00000f0f00000fff00000f0f00000ff00ff00ff000000ff000000ff000000ff00ff0000ff00ffff00ff0000ff00ffff00ff00ff00ff000000000000000000ffffffffffff0000ffff0000ffff0000ee00aa00cc000000ee00aa00cc000000000fffff000fffff00ffffff00ffffff
  | 1, 1 => 0xf0f0f0f0f0f00000f0f00000f0f00000aa00aa00aaaaaaaaaa00aa00aaaaaaaafffffffff0f0f0f0fffffffff0f0f0f0ee00ee00ec00ec00ee00ee00ec00ec00cccc8888cccc8888cccc8888cccc8888aa88aa88aa88aa88aa88aa88aa88aa88cccccccccccccccc0000000000000000ffffaaaaf0f0a0a0ffffaaaaf0f0a0a0
  | 1, 2 => 0xcc00ffffcc00ffffcc00ffffcc00ffffcccccccccc00cc00cc00cc00cc00cc00eeeeeeee88888888eeeeeeee88888888ffffffff88888888ffffffff8888888800000000ffffffff00ff00fffffffffff0f0f0f0f0f0f0f0f000f000f000f000f0f00000f0f00000ffff0000ffff0000cccccccccccc0000cccccccccccc0000
  | 1, 3 => 0xcc00cc00cc00cc00cc000000cc000000ccccccccccccc0c0ccccccccccccc0c0a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5ffff0000ff000000ff000000ff00000000000000f0f0f0f000000000f0f0f0f033ff000033ff000033ff000033ff0000cc00cccccc00cccccc00cccccc00ccccaaaaaaaaaaaa0000aaaaaaaaaaaa0000
  | 1, 4 => 0xccccccccccccccccccccccccc0c0c0c0ffffffff00000000ffaaffaa00000000ff00ff00aa00aa00aa00aa00aa00aa00fafafafafafafafafafafafafafafafafff0fff0fff0fff00000000000000000cccccccc88888888cccccccc88888888fff0fff0f0f0f0f0ff00ff0000000000ffffffff00000000eeeeeeee00000000
  | 1, 5 => 0xf0f0c0c0f0f00000f0f0c0c0f0f00000f0f0c000f0f0c000f0f0c000f0f0c000fafa0000f0f00000fafa0000f0f00000aaaa8888aaaa8888aaaa8888aaaa8888ff000000fff00000ff000000fff00000ff00ff00ff00f000ff00ff00ff00f000eeee0000aaaa0000eeee0000aaaa0000ffff0000ffff00000000ffff0000ffff
  | 1, 6 => 0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ffffffffaa00aa00aa00aa00aa00aa00cccc0000cccc0000cc000000cc00000033330000333300003333000033330000ff00ff00ff00ff00ff000000ff000000aaaaaaaa00000000aaaaaaaa00000000f0f00000f0f00000ffffffffffffffffaa00aa00aa000000aa00aa00aa000000
  | 1, 7 => 0xf0f0f0f00f0f0f0ff0f0f0f00f0f0f0fff00ff00cc00cc00ff00ff00cc00cc00ffffffff00000000cccccccc00000000fc00fc00fc00fc00cc00cc00cc00cc000f0fffff0f0fffff000000000000000055005500550055005500550055005500aaffaaffaaffaaffaaffaaffaaffaaffcc88cc8888888888cc88cc8888888888
  | 1, 8 => 0xaaa00000aaa00000aaa00000aaa00000f0f0f0f0f0f0f0f0a000a000a000a000ff00ff0088008800ff00ff0088008800eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee0f0f0f0f0f0fffff0f0f0f0f0f0fffffcccccccccc00cc00cccccccccc00cc00aa00ff00aa00ff00aa00ff00aa00ff0000ff00ff00ff00ffff00ff00ff00ff00
  | 1, 9 => 0xffffffffff000000ff000000ff000000ffff0000ffff0000ffff0000f0f00000ccccc0c0ccccc0c0ccccc0c0ccccc0c0f0f0f0f0f0f0f000f0f0f0f0f0f0f000fcfc0000fcfc0000fcfc0000fcfc0000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0000000000000ffffffffffffffffffff0f0f0f0f0f0f0f0f0000000000000000
  | 1, 10 => 0xaaaaaaaaaaaaaaaaaa00aa0000000000ffffffffff00ff00ff00ff00ff00ff000f0f00000f0f00000f0f00000f0f000000ff0fff00ff0fff00ff0fff00ff0fffffcc0000ffcc0000ffcc0000ffcc000000000000f0f0000000000000f0f00000555555555555555555ff55ff55ff55ff0f0f0f0f0f0f0f0fffffffffffffffff
  | 1, 11 => 0xaaaaaaaa55555555aaaaaaaa55555555ffffffffccccccccccccccccccccccccffffffffffff0000ffffffffffff0000ffff0000fff00000ff000000ff000000aa00ffffaa00ffffaa00ffffaa00ffff00000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00ffcfc0000fcfc0000cccc0000cccc0000
  | 1, 12 => 0xaaaaaaaaaaaaaaaa0000000000000000ffff0000fff00000ffff0000fff00000ff00ff00f000f000ff00ff00f000f000ff00ff00aa00aa00ff00ff00aa00aa00eeeeeeeecccccccceeeeeeeeccccccccccc00000ccc00000cc000000cc00000011ff11ff55ff55ff11ff11ff55ff55ffaaffffffaaffffffaaffffffaaffffff
  | 1, 13 => 0xffff0000f0f000000000000000000000ffaaaaaaffaaaaaaffaaaaaaffaaaaaa0000ffff0f0fffff0000ffff0f0ffffffffff0f0f0f0f0f0fffff0f0f0f0f0f0f0f00000f0f00000f0f0f0f0f0f0f0f00000ffffffff00000000ffffffff0000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0ffffffffffffffffaaaaaaaaaaaaaaaa
  | 1, 14 => 0xffffff00f0f0f000ffffff00f0f0f000ccc0cc00ccc0cc00ccc0cc00ccc0cc0033000000330000003300000033000000aa00aa00aa00aa00aa000000aa000000ff000000ffff0000ff000000ffff0000fafa0000fafa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa000000000000cccc3333cccc3333cccc3333cccc3333
  | 1, 15 => 0xfffff000fffff000fffff000ffffff0f00000f0f00000a0a00000a0a00000ff00aa00aa00aa00ff00000000000000aa880000aa880000aa880000aa880000000000000f0fffff000000000f0ffffffffffffff0f0f000fffffffff0f0f00011ff11ff11ff11ff11ff11ff11ff11ffcccccccccccccccccccc0000cccc0000
  | 2, 0 => 0xf0f00f0ff0f00f0ff0f00f0ff0f00f0faaff0000aaff0000aaff0000aaff0000eeeeeeee00000000eeeeeeee00000000ffff00000000ffffffff00000000ffffcc00cc00cc000000cc00cc00cc000000aaaaaaaaaaaaaaaa5555555555555555ffff0000fcfc0000ffff0000fcfc0000ccccccccc0c0c0c0ccccccccc0c0c0c0
  | 2, 1 => 0xf0f0f0f000000000f0f0f0ffafa0000fafa0000fafa0000fafa0000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0f0f0f0f000000000f0f0f0f000000000aa00aa0088008800aa00aa0088008800f0f0f0f0f0f0f0f0f0f00000f0f00000fff0ff00f0f00000fff0ff00f0f00000fafafafafafafafaaaaaaaaaaaaaaaaa
  | 2, 2 => 0xf0f0f000f0f00000f0f0f000f0f00000ff00ff00cc00cc00ee00ee00cc00cc00f0f0fffff0f0fffff0f0fffff0f0fffffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfceac0eac0eac0eac0eac0eac0eac0eac0fffffffff0f0f0f0ccccccccc0c0c0c0aaaaaaaa88888888aaaaaaaa88888888c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
  | 2, 3 => 0xf0f0f000f0f0f000f0f00000f0f00000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaafffff0f0fffff0f0fffff0f0fffff0f00000ffff0000fffffffffffffffffffffffffffff0f00000f0f00000f0f00000ffffffffffffffffff00ff000000000055ff000055ff000055ff000055ff0000ffffffffffff0000ffff000000000000
  | 2, 4 => 0xcccccc00cccccc00cccccc00cccccc00999999999999999999999999999999990000ffff0000ffff0000ffffffffffff0000ffffffffffff0000fffffffffffffffffffffff0fff000000000000000000f0f0fff0f0f0fff0f0f0fff0f0f0fffff00ff00ff00ff0000ff00ff00ff00fff0f0f000f0f0f000f000f000f000f000
  | 2, 5 => 0xfffffffffcfcfcfc0000000000000000aa00aa00aa00aa00aa00aa000000000000ffff0000ffff0000ffff0000ffff00f0f0f000f0f0f0000000000000000000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0fff0fff0f0f0f0f0fff0fff0f0f0f0f0cccccccccccccccccc88cc88cc88cc88f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
  | 2, 6 => 0xff00ffff00ff0000ff00ffff00ff00ff0000ffff0000ffff0000ffff0000ffffffffff0000000000000000fffffffffffffffffffffffff0f0f0f0f0f0f0f0ff00ff00ff00ff00ee00ee00ee00ee00fffffffff0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ffffffffff0f0f0f0f0f0f0f0f0f0f0f0
  | 2, 7 => 0xffffffffffffffffff00ff00ff00ff00f0f0f0f0f0f0f0f0fff0fff0fff0fff0eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaafffffffff0f0f0f0ffff0000f0f00000eeee0000eeee0000eeee0000eeee0000ffffffffff000000ffffffffff0000000000ffff0000ffffffff0000ffff0000ff00ff00ff00ff00ff00ff00f000f000
  | 2, 8 => 0xffffcc00ffffcc00ffffcc00ffffcc000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0affffffffccccccccffffffffcccccccccccccccc00000000cccccccc00000000ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ffffffffaaaaaaaaaaaaaaaaaaaaaaaafcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0
  | 2, 9 => 0xffffffff00000000ffffffff0000ffffaaaaaaaaaa00aa00aaaaaaaaaa00aa00fff0fff0fff0fff0fff0fff0fff0fff0ccccffffccccffffccccffffccccffffccff0000ccff0000ccff0000ccff0000aaaa8800aaaa8800aaaa8800aaaa880013131313131313131313131313131313ccffccffccffccffccffccffccffccff
  | 2, 10 => 0xffffccccffffccccffffccccffffccccfff0fff0fff0fff0ff00ff00ff00ff00ff00ffffff00ffffff00ffffff00ffffaaaaaaaaaaaaaaaaaaaa0000aaaa0000ffffaaaaffffaaaaffffaaaaffffaaaaffff0000ffff0000ffffffffffffffffccccffccccccffccccccffccccccffccaaaaaaaaaaaaaaaaaaaaaaaa00000000
  | 2, 11 => 0xffff0000fafa0000ffff0000fafa0000fcfcfcfcfcfcfcfcccccccccccccccccffaaffaaffaaffaaffaaffaaffaaffaa55505550555055505550555055505550ccccccccccccccccccccccccffffffffccffccccccffccccccffccccccffcccccccccccccccc0000cccc0000cccc000033333333333300003333333333330000
  | 2, 12 => 0xffccffccccccccccffccffccccccccccffff0000cccc0000cccc0000cccc0000ff00cc00ff00cc00ff000000ff000000ee00cc00ee00cc00ee00cc00ee00cc00f0f0fff0f0f0fff0f0f0fff0f0f0fff0ececececececececececececececececcc00cc00cc00cc00ff00ff00ff00ff00f0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5
  | 2, 13 => 0xf000f000f000f000f000f000f000f0000000000f0f0f0fffffffffffffffff3333ffff3333ffff3333ffff3333ffffffffffffff00ff00ffffffffff00ff00f0f0f0f0f0f0f0f0f0000000f0000000f0f0fffff0f0fffff0f0f0f0f0f0f0f0ffffffffffffffff000000000000fffffffffffff0f0fffffffffffff0f0ffff
  | 2, 14 => 0xff00ff0fff00ff0fff00ff0fff00ff0fffffffff0f0f0f0f0000000000000000ff00ffffff00ffffff00ff00ff00ff000000cccc0000cccc0000cccc0000cccc00ff00ff00ff00ff00ffffff00ffffff0f0f0f0f0f0f0f0f0f0f0f0f00000000f5f5f5f5f0f0f0f0f5f5f5f5f0f0f0f0f0fff0fff0fff0fff0fff0fff0fff0ff
  | 2, 15 => 0xaaffaaffaaffaaffaaaaaaaaaaaaaaaaffffffffffffffffccccccccccccccccaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0cccc00cccccc00cccccc00cccccc00ccffffffffffffffffcc00cc00cc00cc00ffffff00ffffff00ffffff00ffffff00fffffafaf0f0f0f0fffffafaf0f0f0f0ffffffffffffffffffff000000000000
  | 3, 0 => 0xffffffff00000000ffffff0000000000f3f3f3f3f0f0f0f0f3f3f3f3f0f0f0f0cccccccc88880000cccccccc88880000fffffffffafafafa0000000000000000ffccffccffccffccffccffccffccffcc55550000555500005555000055550000ff00cc00ff00cc00ff00cc00ff00cc00fcfcf0f0fcfcf0f0cccc0000cccc0000
  | 3, 1 => 0xaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0fafafafaf0f0f0f0fafafafaf0f0f0f0fffffffffafafafaaaaaaaaaaaaaaaaa000000000f0f0f0f0000000000000000eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaff00ff00ff00ff00ff00cc00ff00cc00f0f0f0f0f0f0f0f0fffff0f0fffff0f0000000000000000000ff00ff00ff00ff
  | 3, 2 => 0x55554444555544445555444455554444ff33ff33ff33ff33ff00ff00ff00ff000000000000000000f0f0f0f0f0f0f0f0000000000f0f0000000000000f0f0000050505050505050505050505050505050000f0f00000f0f00000f0f00000f0f003030303030303033333333333333333fffffffffafafafafffffffffafafafa
  | 3, 3 => 0x33333030333330303333303033333030fffffffff0f0f0f0fcfcfcfcf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f0ffffaaaaaaaaaaaaffff000000000000aa00aa00aa00aa00aaaaaaaaaaaaaaaa030303030f0f0f0f030303030f0f0f0faa00aa00aa00aa00ff00ff00ff00ff00ff00ff00ffffffffff00ff00ffffffff
  | 3, 4 => 0xaa88aa00aa88aa00aa88aa00aa88aa000f0f0f0f0f0f0f0f0f0f00000f0f0000aaaaaaaaaaaaaaaaffffffffffffffff0000000000000000aaaaaaaaaaaaaaaaec00ec00ec00ec00ec00ec00ec00ec00ffff0000ffff0000fff00000fff00000ccccccccddddddddccccccccddddddddf0f000f0f0f000f0f0f000f0f0f000f0
  | 3, 5 => 0xffff00000f0f0000ffff00000f0f0000ff00ffccff00ffccff00ffccff00ffcc11111111111111111111111111111111eeaaeeaacc00cc00eeaaeeaacc00cc0000ff00ff00ffffff00ff00ff00fffffff0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ffffaa00ffffaa00ffffaa00ffffaa00fe00fe00fe00fe00fe00fe00fe00fe00
  | 3, 6 => 0xffff0000ffff0000000000000000f0f0f0f0f0f0f0f0fafafafafafafafacccccccccccccccccc000000cc000000aaffaaaaaaffaaaaaaffaaaaaaffaaaaeecceecceecceecceecceecceecceecc00aa00aa00aa00aa00aa00aa00aa00aaffffff00ffff0000ffff0000ffff0000fafafafaf0f0f0f0aaaaaaaa00000000
  | 3, 7 => 0x55555555555555555500550055005500fffcfffcf0f0f0f0fffcfffcf0f0f0f0aaffaaffaaaaaaaaaaffaaffaaaaaaaa55555555550055005555555555005500fff0ff00fff0ff00fff0ff00fff0ff00fcfc0000f0f00000fcfc0000f0f000000000555500005555000055550000555533003300330033003300330033003300
  | 3, 8 => 0xff00ff0000000000ff00ff00000000ff00aa00ff000000ff00aa00ff000000ffffffff00000000aaaaaaaa00000000fffffffffff0fff0ff00ff00ff00ff00aaaa0000aaaa0000aa000000aa000000eeee0000cccc0000eeee0000cccc0000fff0f0f0fff0f0f0fff0f0f0fff0f0f0f0000000f0000000f0000000f0000000
  | 3, 9 => 0xf0f0f0f0f0f00000f0f0f0f0f0f0000ffffffff0f0f0f0fffffffff000000000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c00ff00f000ff00f000ff00f000ff00f000ff00ff55ff55ff00ff00ff55ff55ffff00fa00ff00fa00ff00fa00ff00fa00ccccccccccccccccccccffffccccffffeca0eca0eca0eca0eca0eca0eca0eca0
  | 3, 10 => 0xf0f0f0f0f0f0f0f0f0f0f0fff000000ff00ff00ff000000ff00ff00ff00ff00fc00fc00ff00ff00fc00fc00cccceeeecccceeeecccceeeecccceeeeffffffff0000ffffffffffff0000ffff00000000ffffffff00000000ffff0000ff00ff00ff00ffffff00ff00ff00ffffcccccccc88008800cccccccc88008800
  | 3, 11 => 0xffff0000ffff0000ffff0000aaaa0000cccccfcfcccccfcfcccccfcfcccccfcfffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff000000ff00ffffffffff00ff00ffffffffffaaaaaaaaaaaaaaaaaaffaaffaaffaaffbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaaffccffcccccccccccccccccccccccccc
  | 3, 12 => 0xccccccccfcfcfcfcccccccccfcfcfcfc000000000000ffff0000ffff0000ffffececa0a0ececa0a0ececa0a0ececa0a0f0f0fffff0f0ffff0000ffff0000ffff00000000ff00ff00ff00ff00ff00ff000000ffff000000000000ffff00000000ccccccccccffccffccccccccccffccff00000000000000005555555555555555
  | 3, 13 => 0xf0f0fafaf0f0fafaf0f0fafaf0f0fafaff00ff00fff0fff0ff00ff00fff0fff0f0fff0fff0fff0ff00ff00ff00ff00ff0000000000ff00ff00ff00ff00ff00ffffffccccf0f0c0c0ffffccccf0f0c0c0ff00ff00aa000000ff00ff00aa000000ccccffffccccffffcccccccccccccccc00000000555555555555555555555555
  | 3, 14 => 0x33333300333333003333330033333300aaaaaaaaaaaaaaaaeeeeeeeeeeeeeeee00000f0f0f0f0f0f00000f0f0f0f0f0f00000000ffff0000ffff0000ffff0000fffffffffffffffffffffffff0f0f0f0ccccffffccccccccccccffffccccccccffff0000ffff0000cccc0000cccc00000000000000000000ff00ff00ff00ff00
  | 3, 15 => 0xfc00fc00fc00fc00fc00fc00fc00fc00fafaaaaaf0f00000fafaaaaaf0f00000ccccfcfcccccfcfcccccfcfcccccfcfcf5f5f5f5f5f5f5f55555555555555555aaff00ffaaff00ffaaff00ffaaff00fffafaaaaafafaaaaafafaaaaafafaaaaaffffffffffffffff00ff00ff00ff00fffffc0000fffc0000fffc0000fffc0000
  | 4, 0 => 0xfffffffffff0fff0fffffffffff0fff0000000000f0f0f0f00000000fffffffffff0f0f0fff0f0f0ff000000ff000000fefefefef0f0f0f0fefefefef0f0f0f0ffccccccffccccccffccccccffccccccfffffffff0f0f0f0ffffffffffffffff000f000f000f000f00ff00ff00ff00fffffffffff0f0a0a0fffffffff0f0a0a0
  | 4, 1 => 0xf0f0f0f0f0f0f0f0fffffffff0f0f0f03300ff003300ff003300ff003300ff00ffaaffaa00000000ffaaffaa00000000ffffffff00000000ffccffcc00000000f000f000f0f0f0f0f000f000f0f0f0f0f0f0f0f0f0f0f0f0a0a00000a0a00000aaa0a0a0aaa0a0a0aaa0a0a0aaa0a0a0ffffffff0000ffff0000ffff0000ffff
  | 4, 2 => 0xfffff000fffff000fffff000fffff000ffff0000ffff0000ffff0000ff000000ff00ff55ff00ff55ff00ff55ff00ff55ff00ff00ff00ff00aa00aa00aa00aa00aaeeaaeeaaeeaaeeaaeeaaeeaaeeaaee0000ff000000ff000000ff000000ff00cccc0000cccccccccccc0000ccccccccff11ff11ff11ff11ff11ff11ff11ff11
  | 4, 3 => 0xffffffffaa00aa00ffffffffaa00aa000f0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f000f000f000f0000ff00aa00ff00aa00ff00aa00ff00aa0000ffff0000ffff0000ff000000ff00ccccccffccccccffccccccffccccccfffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000000000000000ffffffff
  | 4, 4 => 0x333333333333333333330000333300008888888888888888aaaaaaaaaaaaaaaafffffffff0f0f0f0ffffffffa0a0a0a0ffffffff00000000ffffaaaa0000000000ff00ff00ff00ff00ff00ffffffffffccfcccfcccfcccfcccfcccfcccfcccfc00000f0f00000f0f00000f0f00000f0fff00fff0ff00fff0ff00fff0ff00fff0
  | 4, 5 => 0xff00f000ff00f000ff000000ff000000ff00ee00ff00ee00ff00ee00ff00ee00ffff0000ff000000ffff0000ff000000eeeeeeeeececececeeeeeeeeecececec0000fff00000fff00000fff00000fff0ffff00ffffff0000ffff00ffffff0000fff0f0f0f0f0f0f0fff0f0f0f0f0f0f011111111555555551111111155555555
  | 4, 6 => 0x3322332233223322332233223322332200cc00cc00cc00cc00cc00cc00cc00ccee00aa00ee00aa00ee00aa00ee00aa0000ff00ff00cc00cc00ff00ff00cc00cc0000000000000000ffff0000ffff0000ffffff00ffff0000ffffff00ffff0000ffffffff00ff00ff00ff00ff00ff00fff0fff0fff0f0f0f0f0fff0fff0f0f0f0
  | 4, 7 => 0xffff0000ffff0000f0f00000f0f00000f0f0f0fff0f0f0fff0f0f0fff0f0f0ff00ff00ff00ff00fffffffffffffffffffafafafafafafafa0000000000000000ffffffffcccccccc0000000000000000ffffffffffffaaaa0000000000000000ff00ff00ff00ff00ff00000000000000ff00ff00ff55ff55ff00ff00ff55ff55
  | 4, 8 => 0xf0f00000f0f0f0f0f0f00000f0f0f0f0ddddddddddddddddccccccccccccccccf0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffff0000ffff0000ffff00ffffff00ffff00ff00ee00ee00ff00ff00ee00ee00aaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0ffffffffff00000000f0f0f0f000000000
  | 4, 9 => 0xf0f0f0f00000000000000000ffffff00ffffff00ff00ff00ff00ff00ccccc0c0ccccc0c0cccc0000cccc0000ff00ffffff00ff00ff00ffffff00ff00000000000000ffff000000000000ffffaaaaaaaaaaa0aaa0aaaaaaaaaaa0aaa0fffff0f0f0f0f0f00000000000000000ff55ff55ff55ff55ff00ff00ff00ff00
  | 4, 10 => 0xfafafafa00000000fafafafa00000000ff00c000ff00c000ff00c000ff00c0000f0f00000f0f0000ffff0000ffff0000ffffffffcc00cc00ffffffffcc00cc00f0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000cccc0000ffff0000cccc0000ffffffffaaaaaaaaeeeeeeeeaaaaaaaaffff0000ffff0000ffff0000ffffffff
  | 4, 11 => 0xaaaaaaaaffffffffaaaaaaaaffffffff00000000aaaaaaaa00000000aaaaaaaaccccccccc8c8c8c8ccccccccc8c8c8c8f0f0fffff0f0ffff0000000000000000ff000000cc000000ff000000cc000000fffffff0f0f0f0f0fffffff0f0f0f0f0fff0fff000000000fff0fff000000000ff000000ff000000ff00ff00ff00ff00
  | 4, 12 => 0xff00ff00cc000000ff00ff00cc000000ffffffff00000000fffff0f000000000fafafafaf0f0f0f00000000000000000f0f0a000f0f0a000f0f0a000f0f0a00000330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc000f0f00000f0f0000000000000000000000000000ffffffff00000000ff00ff00
  | 4, 13 => 0xaaaaffffaaaaaaaaaaaaffffaaaaaaaafffff0f0ffff0000fffff0f0ffff0000f0f0fffff0f0f0f0f0f0fffff0f0f0f0ffff000fffff000fffff000fffff000fffffffffffffffffeeeeeeeeeeeeeeeefcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ff00ff00ff000000ff00ff0000000000000f000f0f0f0f0f000f000f0f0f0f0f
  | 4, 14 => 0xfffff0f000000000fffff0f00000000000000000555555550000000055555555ff00aa00aa00aa00ff00aa00aa00aa00ccccddddccccddddccccddddccccddddfffffffffcfcfcfccccccccccccccccc000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000
  | 4, 15 => 0xffffff00ffffff000000000000000000ff008800ff008800ff008800ff008800ff00ff00ff00ff00ffffffffffffffffff00ff00ff00ff00ff00ffffff00ffffffffffff00000000ffffffff00ff00ffff00ff00ff00ff00ff00f000ff00f000eeeeccccaaaa0000eeeeccccaaaa000000ff00ff00ff00ff0000000000000000
  | 5, 0 => 0xffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaecec0000ecec0000ecec0000ecec0000aaaaaaaaaa000000aaaaaaaaaa000000ffffffffff00ff00ffffffff00000000000f000f000f000f000f000f000f000fff00ff00ff00ff00ff00ff00fffffffffefe0000fefe0000fefe0000fefe0000f0f0f0f0f0f0f0f000000000f0f0f0f0
  | 5, 1 => 0xff00ff00ff00aa00ff00ff00ff00aa00f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffffaaaa0000aaaa0000aaaa000055555555555555555555555500000000ffffffffffffffffffccffccffccffccfffffffff0f0f0f0fffffffff000f000ffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffff
  | 5, 2 => 0xcccc0000cccc0000ccccccccccccccccf0f0f0f0f0f0f0f000f000f000f000f0ffffaaaaffff0000ffffaaaaffff00005555555544444444555555554444444400ff00ff00ff00ff00ff000000ff0000aabbaabbaabbaabbaabbaabbaabbaabbfff0fff0f0f0f0f0f0f0f0f0f0f0f0f0ffaaffaaffaaffaaff00ff00ff00ff00
  | 5, 3 => 0xf0f0f0f0fffffffff0f0f0f0fffffffffffffffffffff0f0fffffffffffff0f0f0f0f0f0f0f0f0f0f0f0fffff0f0ffffffffffffffffff00ffffffffffffff00ff00ff00ff00ff00ff00ff00ff00000000ff00ff00ff000000ff00ff00ff000000000000000000000f0f0f0f0f0f0f0fffffff00ffffff00ffff0000ffff0000
  | 5, 4 => 0xff33ff00ff33ff00ff33ff00ff33ff0000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000f0f0f0f0f0f0f0f00000f0f00000f0f000000000000000000000ffff0000ffff0000000000ff00ff0000000000ff00ff00ee00ee00ee00ee00ee00ee00ee00eefffffffffffffffff0f00000f0f00000
  | 5, 5 => 0xffffffff00000000fff0fff0f0f0f0f0000000000000000000000000ff00ff0000000000ff00ff00f0f0fffff0f0ffffffffffffffffffff0000000000000000ffffffffffff0000ffffff00ff00ff00ff00ff00ff00ff00ffffffff00ff00ffffffffff00ff00ffff00f000ff000000ff00f000ff000000
  | 5, 6 => 0xffffffffaaaaaaaa000000000000000000003333000033330000333300003333ccccccccffffffffccccccccfffffffffafafafaaaaaaaaafafafafaaaaaaaaafffffffff0f0f0f0fffffffff0f00000ffffffffffffffff0000ffff0000ffffffffffff0f0f0000ffffffff0f0f0000ffffffff00000000ffffffffffffffff
  | 5, 7 => 0xffffffffeeeeeeeeffffffffeeeeeeee0000aaaa0000aaaa0000aaaa0000aaaaffffffffffffffffcccccccc00000000eeeecccceeeecccceeeecccceeeeccccfafaf0f0fafaf0f0fafaf0f0fafaf0f0fffcfffcfffcfffcfffcfffcfffcfffcfcccfcccfcccfcccfcccfcccfcccfcccffffffffcccc0000ffffffffcccc0000
  | 5, 8 => 0x333333330000000033333333000000000f0f0f0f000000000f0f0f0f0000000055555555555555550000000000000000ffccffccff00ff00ffccffccff00ff00ffccffccffccffcc0000000000000000ffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ccccccccccccccccffffffffffffffff
  | 5, 9 => 0xffffccccffffcccc0000000000000000fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0ffaa0000ffaa0000ffaa0000ffaa000044444444444444444444444444444444ffffffffffffffffffffaaaaffffaaaaffffccccccccccccffffccccccccccccffffccccffffccccccccccccccccccccffffffffffffffffc0c0c0c0c0c0c0c0
  | 5, 10 => 0xffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cffffccccffffccccffff0000ffff0000eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaafffffffffffffffffafafafafafafafaffffffffffccffccffffffffffccffcc0f000f000f000f000f000f000f000f00ffeeffeeffeeffeeffeeffeeffeeffee
  | 5, 11 => 0xffffaaaa00000000ffffaaaa00000000ff88ff88ff88ff88ff88ff88ff88ff88ffaaff00ffaaff00ffaaff00ffaaff00fffff0f0fffff0f0ffff0000ffff0000ffffffffffffaaaaffffffffffffaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffffffffffffffffffffffffff00ff00fefefefefefefefefefefefefefefefe
  | 5, 12 => 0xccccccccccccccccffffffffffffffffffaaffaaffaaffaa33333333333333330000000000000000ffffffffffffffffcccc0000cccc0000eeeeeeeeeeeeeeee0000000000000000fcfcccccfcfcccccfcfcccccfcfcccccffaaffaaaaaaaaaaffaaffaaaaaaaaaafffffcfcfffffcfcfffffcfcfffffcfc
  | 5, 13 => 0xfa00fa00fa00fa00fa00fa00fa00fa00ffccffccffccffccccccccccccccccccffffc0c0ffffc0c0ffffc0c0ffffc0c0fffffffff000f000fffffffff000f000ffffffffffffffffffffffffaaaaaaaaffccffccffccffccff00ff00ff00ff00ffffffffffffffffaaaa0000aaaa0000ffccffcc00000000ffccffcc00000000
  | 5, 14 => 0xfff0fff0ff00ff00fff0fff0ff00ff00ffffff00ff00ff00ffffff00ff00ff00fff0fff0fff0fff0f0f0f0f0f0f0f0f0ffff8888ffff8888ffff8888ffff8888ffffffffffffffff8888888888888888ffff0000000000000000000000000000fffffff0fffffff0fffffff0fffffff0ffccff00ffccff00ffccff00ffccff00
  | 5, 15 => 0x50505050505050505050505050505050fffffffffffffffffff0fff0fff0fff0fffffffffffffffff0f0f0f000000000ffffff0000000000ffffff0000000000ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeeff00ff00ff00ff00f000f000f000f000fffffffffffffffffffff0f0fffff0f0
  | 6, 0 => 0xffffffffffffffffffffff00ffffff00ffffffffa0a0a0a0ffffffffa0a0a0a0fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f00000000000000000ff00ff00000000000000000000000000fffffffffffffffff000f000f000f000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x240801c044018050080101140000c02004004
  | 5, 0, 0 => 0x900c02004045000090441c0040450180c06c020040460181a0440200404600010064080600450001005c0801c0450001005c0b01c0450001604c020281550001404c0b0280d500012044020040050000904402004045000090440202804500009044020040d5000060400801c0450000f038020040d5000090300b028045
  | 5, 0, 1 => 0x100302b0a8045000100640801c04500029024110080150002804c0b004275000260380200415500025038020040d50000609008004045000100642300804500010030130880450001004c0801c0d5000100640808404500016064080040450001002007010205000190200707c04500009044020780450001006408074045
  | 5, 0, 2 => 0xc0ec020040050400506402004046000090440800404500009008010e804500039044020040d5000100302b0e00450183703802004046000360380200400500010064350d0045000330440200432500010020070c4045000090381c0c00450000600c0200404500011008010bc0450002e038020040d5000100642d0b0045
  | 5, 0, 3 => 0x29040190200750001604c080041550003e04c0b0281550003604c0b028275000100f40801c045000030f002004275
  | 6, 0, 0 => 0x120301302c0a09d8000243603802004046000360ec130080109d8000504b04c020040d60000c1284902c01011800040401200b004046000100300b11c46011800114100300b02804600010030131100a011800040110640210c0460001004c0b01c420118060680c03802004047000090301100801011800104360381300801600010100130700a01180004011008010343f6
  | 6, 0, 1 => 0x1016458008300118000401115c0200404600036038131580109d8000240c0381c004046000290400c04c55005800040111500200404600014038130080a0358000401114c020040460001004c52028420118000400c04c510040460001004c0801c420118000405013c0b0040460001005c0e070300118000401106402138046000100304d0b0460118000404c04c02028046
  | 6, 0, 2 => 0x1004c4d0b0420118000400c18c0a0103f600010030620080a011800040110640b0c00460001004c0b11c420118000400e0641c1380460001018460004040fd8000304904c0a17c046000100443d008010358000400c04c0b060046000100301302c5e0118000180c1740b00404600010044190081e011800040111700216c0460001005c0e008011698000300b0284607c046
  | 6, 0, 3 => 0x10184130086b0118000406104c020c0046000101404f1a8010118000406904c0b028156000290400c04c6302980004068064020280460001302c0a1081f01180004011064080c00460000e04c02004670558000d80e04c0117c276000100301301c660118000500e04c020040d60001004c65028420118000400c04c080600460001005c0e020010118000404004c02004646
  | 6, 0, 4 => 0xc0ec750080109d8000400e04c740b004600010030191cc010118000401100801034726000100301302c7101180004070064020040460003600c130080109d800040110f402028046000100301311c660118100dc0e06402004047000101bc19008011b98000f80e04c0117c1560001004c0b1b44201180004011070010c40460003604c020046c09d800018110080107c046
  | 6, 0, 5 => 0x100443d008010118001f410030131cc0460000c124130087c0118000400c02c2a0103f6000090300e0081e011800040110647b00404600010030130287a01180004061008790103f60000c04c0a1981f0118000401302c011e00460003e04c020046c055800040110645600404600010044190285f0118000400c04c0b07404600010044191dc010118000400c04c76028046
  | 6, 0, 6 => 0x5013c020041f0118000400c04c2b0280460001003013148070118000308404c02004046000100445c070010118000400c18802004836000290400c0640b0298000e482038020040460001003013204010118000400e0640801c0460001004c020048001180004061070010103f6000100300b1fc040fd8000303e04c0b02804600010030130201d0118001f8290400c02c0a6
  | 6, 0, 7 => 0x241100801011400040860381c004046000100301302c6b011800044190083007c046000100301902c8a011800030490080a0103f6018100440200404225c0004011120020040460000c1240b004460118000185d04402004046000102200e008300118000a4100301302c7f600010044130080121d8000408204c0b0280460001021811008010118000408504c020040d6
  | 6, 0, 8 => 0xc0581302c010118000408523c020040460004904c0b00442011800038190703007c046000100642d0080101180004017008010e80460001004402004041c98000a40c124130080a60003603802004270fd8000301302c0707c046000100301314847011800040110081e0c404600010044020c0040818000301302c8e07c0460008d0400c230010118000400e0648b0c0046
  | 6, 0, 9 => 0x100381307030035800018100300b028046000100300e04c9501180025010030131340460001005c0e0c05f0118000301302c0124c0460001014092008010118000301604c080040460003e03802004150fd8000a4102440e00830600010100130285f011800030131480a07c0460000c04c0801c1f0118000401104c020c00d6000100381c0c0040818000500e04c900040d6
  | 6, 0, 10 => 0x10270190080101180004017008301b00460000c02c0a07c9b0118000400c04c0a26804600010030132640a0118000401902c010e8046000100445c0081e0118000500e064020040d60001005c0e008980118000400c04c08084046000100301325c0a011800040610081e0103f600010030132587c01180004011008010c81560000c04c4d0b01f0118000400c04c35028046
  | 6, 0, 11 => 0x1004c190200701180004017044080040460001004419288010118000400c284020280460000c038132802c0118000400c04c9f0280460001005c0e27801011800040170440b004046000100443d24001011800030490080120c3f60002904011064020298000400c0380227404600010064080043a0118002341002c0a10804600009030020046c0118000304904c01198046
  | 6, 0, 12 => 0x60500e008300118000400e04c02004a860001004419004660118000500e04c1c0040d60008d0400c028660118000400c038a70043260000c298130080a0118000400c04c0b29404600010030a404c730118000304904c520280460000c124130080128d8000501104c020040d600010044190701e0118000400c04c230080460002904011064020058000401106402228046
  | 6, 0, 13 => 0x7d04419008b20118002c41004402004046000100301302cb0011800018100440202804600010044af00801011800048110640200427600010044ae02c01011800040112b4020040460001004419008ac0118000401106402060046000ab0080107c9b011800040400080a0103f60001005caa008010118000404002c01118046000100300b028460118000400e064a9008046
  | 6, 0, 14 => 0x1005c0e00801035800064020043a07c046000100300b0e0040fd8000401302c0a10804600010038ad070010118000400e2dc1c2b0046000100301302cb60118000404004cb5028046000101a019070010118000303b0080109c3f6000290404004c02029800040110640b01c046000101841302c0101180004011064012d0046000102cc13008010358000400c0200a118046
  | 6, 0, 15 => 0x8d0400c1480a011800234100300801c0460001004402004042ed80004011008011180d60001004419008ba0118000400c04cb50280460001004419008b9011800040110f41c00404600036038130083009d8000a4090300e008016000060401100801011800234100300b01c04600010008010e8040818000400c04cb80280460001004419020070118000a41005c0e008306
  | 6, 1, 0 => 0x8d0300b0281f011800030be04cbd00404600010064080040701180005c0e0700107c0460008d0400c1342c0118000f80e04c020c01560001021419008010118000404004c011980460001003013028660118000500e04c020780d60001005c4b0080101180004011064020740460001004419148010118000400c04cbc02804600017044020041f01180004013008010e80d6
  | 6, 1, 1 => 0x100440b004040818000cc170380200404600010044cb328010118003241004413008016000100300b02804321800040110640231c046000100300b028c60118000441902c0107c04600010030c504cc4011800040110080130c0460000c12413308010118000400c04c0b3040460002904011008010c58000400c300130080160001003063028460118000300e2fc02004046
  | 6, 1, 2 => 0xe0a0130080109d8000401104c0b0040d60006104c020041f011800340100300b0280460001033c1300801055800040110200101020600010100131480a01180004011064020c0046000103380e008010c98000401318c0a108046000100441933401011800040113300200404600011064080041f0118000f811064020040460000c17402004640fd8000406806402078046
  | 6, 1, 3 => 0x1034c1902c010118000400c04c0801c046000110581900801011800040110641e17c0460001004413020010358000400c02c0a0103260002904011170020058000400e2dc1c0c0046000100381907030011800044020041f348046000100301302cd10118000a410184020043f6000091a40e00801055800040110f4020780460003e03819070010118000400c04c0b01c046
  | 6, 1, 4 => 0x1024411008010118000400c1800a0103f6000101a019008340118000400c24852028046000100300b1fc460118003680c0381300801600010030d9008010118000400e360300103f60001003073004040fd8000400c04c0b35c0460001004419008210118000d8d604c02004276000100a01302c0101180004011064c2004046000100300b028d50118000401900801350046
  | 6, 1, 5 => 0x290400c02c0a0fd8000a410044190700160000c03813008df01180001836038020040460001404c020046c0358000d80e04cde004276000100301702c0a0118003741404c0b0280460001037002004040c98001001302c0107c0460000c04c0b0281f0118000a410030131cc016000100640b028420118000400c02c0a26c0460001004413008db0118000406f04c0b004156
  | 6, 1, 6 => 0x1010013308010118000406104ce20040460001003013008e101180004011008010100060001003019028660118000cc0c0380200432600010030130b42c011800044020041f0102060000604424008010118000d80e0080111827600010064023803a0118000305d04c022d80460008d0304902c010118000406f04c08004156000102440e070010118000300e008010bc046
  | 6, 1, 7 => 0x1003819070e90118000500e008010343f60002904011064020798000301318c0a07c046000491001302c010118000304904c0b0280460000604011070010118000400e070300c4046000ab04c020041f01180004011064023a0e76000100441937801011800040e63940200404600010030ae02c0a0118000400c3901338c0460003e0380200446055800044130080107c0d6
  | 6, 1, 8 => 0x1005c0e0700a0118000400c04c350d0046000140383d008010358000e4101840200404600010030191480a0118000401104c022600d60001003019020070118000304904c0b0040460001004402004ed011800234101840200404600010064020043a011800040ec0300b028046000360381302c0109d800040113ac02004046000100301902c0701180003813008013a8046
  | 6, 1, 9 => 0xc0640b0281f0118000401104c023c8046000290406806402005800040110640b0280460003603813008f109d8000405013c1c0040460001009411008010118000400e04cf000404600010030191342c0118000401100801010ef60001005c1100801011800030492480b004046000100381c004ed0118000304904c080040460003e0381302c01055800040ee0640201c046
  | 6, 1, 10 => 0x6040110081e0118000e40c038020040d6000103dc1100801011800234101000b0040460008d0400c02c0a011800040250381c00404600010044190703001180004002004800103f6000100300b0280408180004011064f60040460000c124131a80101180004011064013d4046000100301327cf4011800040170381c004046000060303b008010118003cc1302c0107c046
  | 6, 1, 11 => 0xfa04011008010118000240e008011080460008d040dc00801011800040110f002004046000101841300801011800040112b80200404600010030131806b011800040110640800404600010030130b0f90118000500e00801034726000100301302c0a0358000e4100300b0280460003e038133e001055800040110640b00404600029040110f4020058000400e04c1c3c8046
  | 6, 1, 12 => 0xdd040130200701180004002004310e80460001013c02004ff0118000404004c0b028046000101404f0081e0118000400e0641c01c0460003e2cc130080105580004017038021380460001004402004fe011810030fd04c0200404700010044193e00101180023410044020040d600010044191a8010118000400c04c0b3f00460001004402004d201180004011008013ec046
  | 6, 1, 13 => 0x4019020070114000410904402004046000100d80e008010c98000404004c0b004046000100301302c0a0118002341003063028046000100300e0ad080118000240c0380b0040460001003013134a20118000400e41c020040460001004c024183a0118002500c038134140460010403813008010118000400c04d032c0046000100300e04c024098000410103900004046
  | 6, 1, 14 => 0x100440b0043101180004068064cd00404600010370130080101180023433044020040460400c06c1900801011c00040b30641c00404600010044580083001181a040110640200404700011064020041f0118000d80e0f00200427600010170020043a011800040402480b004046000100309202c0a0118000404004c08004046000100310a02c0a011800030490640b004046
  | 6, 1, 15 => 0x290400c02c0a119800040131cc01108046000101840b004040fd800374250380200404600010044193102c0118000400c02c0a43c046000100641c0043a0118000400e4381c43404600033044130080109d80004011020010c40460001003073004460118000401104c020040d60008d0310c02c0a0118000400c04c0b42c0460000904402004040558000404004c6a004046
  | 6, 2, 0 => 0x4904419008010118000401117008004046000104540b028420118000400c0391444c046000b10a410044020058000400c039120048960001005c11070010118000240e044020040460001002c0a108040fd8000401123c02004046000100445c02c010118000300e04cbd4440460001004419008980118000400c04c4d4400460400c0141300801011c000400e0f41c0c0046
  | 6, 2, 1 => 0x11008010c41f011800040400640b004046000100301902c0a0118000400c0ec020043260008d0f80e008010558000400c028660103f60007e0400c02c0a0118000f80e008010542060002901810044020058004600e04c020042760008d0d80e0080109d80004019070301b00460001004c991b4420118000a41004c0b0284260001004517008010118000400c04d16004046
  | 6, 2, 2 => 0x100441947802011800184020041f0103f6000290405013c020058000411d0640b0280460001005c110081e0118004703e038130080160001000c3c008010118000500e008011180d6000100300e158010c98000a41003013028666000100451b00801011800040190081e0e80460000c4681302c0109d8000401104c0246404600010030b702c0a011800040f304c0b004046
  | 6, 2, 3 => 0x1009019020010118003241403813008016000290400c04c0b01d8000400c39402005236000100300801c040fd8000d80e04c02004276000100d81302c0a01180004011008014880460001003013008014858000401148002004046000100441900801035800040110640238004600011170020041f0118000400c02c070103f60001033c19008010118000401147c02004046
  | 6, 2, 4 => 0x49100130080120d80004011065270040460003e0390a008010558000400c03813498046000060481100801011800030131cc0107c04600010044190201e0118000f80e04c020041560001005c68008010118000400c1342c0103f60000e04c020052509d80004059064020c00460000e04c02005240358000a41003013020076000100f4020043a0118000a41003819070306
  | 6, 2, 5 => 0x10030132580a0118000240c038020040d60001004419008010118000400c02c0a0c40460001004402004044b18000400c02d2b028046000290301302c0a07d8000381604c02004156000101bc19020010118000400c4a80b02804600010030134a40a0118000a41024411008016000290400c04c4d0b18000400c4a0131340460000c02c0a07c040fd8000406104c02078046
  | 6, 2, 6 => 0x101401302c0a011800044190081e07c046000100300e008014c58000400c1700b028046000101404f008c70118000400c4c00b028046000100443d02001011800018100381c0c0046000100300e400014bd800030492480200483600010030131112e0118000400e064cd3a4046000100307502c0a0118003742e038020040460001004c020052d0118000405039402004046
  | 6, 2, 7 => 0x10044023c8040fd8000300e04c020053560003e03819008010558001a0190080107c046000100313402c0a0fd8000480c038020040060002904019008010e98000400c04d330b0046001320f80e008010558000a410044eb00801600036038190080109d800018140440200404600010044130081e03580004017038cd0040460001004c9702842011800040110081e010206
  | 6, 2, 8 => 0xdd0e4110080101180001810008010e80460003e04413008010558000400c1806b0103f60000c04c02005370118000400e064f80c0046000104d813008010118000a48d0400c02c0a60001002c0a1184201180002410044020040460001004413009060118000304904c1c02804600036044130080109d8000443d0080107c0460008d0400c1cc010118000a41005c11008016
  | 6, 2, 9 => 0x290400c04c0b0298000f80e04c020040d60008d0500e008010358000400c4540b028046000104e40e04c020058000400306402004046000100300b028040fd8000d80e1d40200427600010030131cc010118000400c4e0020043260001105813008010558000a410184130080160001004c0801c040558000a41004419020016000ec0500e008010358000401117002004046
  | 6, 2, 10 => 0xa410044020042060005012413008010118000a411064020041f6000100300801c460118000413c0380200415600010038194ec2c0118000400c0f40b02804600036039300080109d80001810044080040460013a09019008010118000400c04c991b4046
  | 7, 0, 0 => 0x100300e04cde02804700010030d604c02004047000100391500830108047000100381302c431080470001003019008015080470008d0400c03802504047000100301104c0b01c0470000c039400080107c047000104fc4004c0b004047000100313f04c0b028047000100381347802108047000100300e4d00117c3f7000120d80e04c02004277000100300e02c1e118047000100313e0380200404700010030134f402028047
  | 7, 0, 1 => 0x1003802420420103f70001003013008013e4047001450300e04d440c0047000290400c4a80e0080170008d0400c2f802004047000100304b04c022c00470008d0400c044020c0047000390400e008011080470000c044020044607c047000450400c0381c0040470001003013158011b004700010030130285f1b0047000100300e008430103f7000100300e04c1c2b00470001050c1300801508047000100306804c1c004047
  | 7, 0, 2 => 0x100300e04c900c0047000100300e0084e0103f7000100300e4540210c0470001051c1104c02004047000290400c038024ac017000100300e00801518047000290400e04c020c04270000c1741302c0107c047000120300e04c1c004277000100300e04c022940470000c04c020043a07c0470008d0400c0380b028047000100300e22c01118047000100313f008011188370001003813008011080d70001003019070011b0047
  | 7, 0, 3 => 0x1320303e03802004047000290400c03813008437000100300e49c011180470000004011064020780460000e04d4c0044207c047000100301352c011b00470008d0401704402004047000100300e1600207804700010038110640b0040470001003134008011b03f7000100300e04c0b528047000290400c03802004317000100301104c0801c047000100304b00801118047000100300e04c01524047000100300e06548004047
  | 7, 0, 4 => 0x100300e04cde004047000100301104c022e4047000100384000801118047000100300e0080a118047000100300e32cca0040470014f0300e04c02004047000c90400c038130080170000c038130094e07c047000100300e0081e0103f7000100314d13c0117c047000100313f04c0b0040470000c04d480046c07c047000100381302c1e1080470008d0400c0381c0c00470000c0381902c0107c0470000c0381c0044607c047
  | 7, 0, 5 => 0x10030131341c004047000101a41104c020041570000c038130c05f07c047000100381106408004047000100300e02c300103f70008d0400c038020045a7001520401104c02004047000290400c038130084e70001003813544011080470001104c020044207c047000290400c03875008017000100300e02c010102070001004419008010c0047000100300e1d402540047000100301104c022e804700010030130045f1b0047
  | 7, 0, 6 => 0x500e04c020040d6000100300e04c015600470001055c0c04c0b028047000100315604c0117c0470001055402004420103f70000c038133102c07c047000101a40e04c025501570008d040170381c0040470001054c5904c020c00470000c0f80e06402004047000100381322c01108047000100300e45402078047000104fc13008011088370007e0400c038020c0047000940400c038133100470008d0400c0380b004047
  | 7, 0, 7 => 0x100386104c020040470000c038130089807c047000100300e2dc020c00470001003013008b9028047000100300e04ca2078047000100380117c46108047000100313f2480b004047000100300e064020c0047000100301104c020740470001012c1300801108047000100301104c52004047000100300e0ac010103f7000100301302c0101c047000100300e064cd004047000100313f04c08004047000102080e04d59004047
  | 7, 0, 8 => 0xe04c1c0044207c047000100300e04c0b0040d7000100308504c020040470001003819070010c0047000105551500801108047000100381349c01108047000100300e02d080103f7000100300e04d5b004047000100300e04c1c2e8047000390400c0380b004047000100300e04c1c2e4047000100301356801508047000dd0500e04c0226004700029234100300e0045f7000100301302c0a010157000290400c038130081e7
  | 7, 0, 9 => 0x100300e58002004047000101400e008010103f700010030130200101c047000100300e0f402078047000102080e0640200404700010038130080a10804700010030131cc020040470008d0415f03802004047000100300e04d5e0c0047000101a40e04c1c004157000100315d04c1c028047000100300e04c022d80470000c04c020c06c07c047000290400c0381302c307000100300e04c025700470008d0400c03808004047
  | 7, 0, 10 => 0x120401106402004047000100396300801108047000100300202c0a0103f7000290400c0385c0080170002923410030020046c7000290400c03930008017000100305d04cc2004047000290400c0381358801700010008011186c1080470000c038020041f3480470008d0400c39402028047000290400c5841300801700010030e406402004047000100301314801028047000100300e008380103f7000290415504c02004427
  | 7, 0, 11 => 0x100300e064c2004047000104740e064020c0047000100300e4d002004327000120300e1d402004277000104740e064cd0040470000c0441302c0107c047000000406806402004046000100316704c0b004047000100301307001508047000100300e04d66004047000100316504c02004047000100300e04c1e19804700010030be04c020280470001003013590020c0047000100300e0641e17c047000100313f04c6a004047
  | 7, 0, 12 => 0x100391432801108047000100300e04d4c0c0047000100306804c020780470001003813008011080470001004c19008010e804700010030115ac02004047000dd0401104c0117c0470001004402004040542070008d0400c038f8004047000100313f04c0b004837000100300e5a802004047000100300e04c02005697001680400e008011080470008d0400c0386a004047000100303b008010103f7000290405003813008017
  | 7, 0, 13 => 0x16e0400c03802004047000100300e064015b4047000100300e0285f0103f7000120300e04c02078277000100313f04c0211c0470000c0f81104c020040470016c0305d04c020c004700010030190081e1b0047000dd3b01403802004047000100304b04c0b0040470007e0a410030110080170001003011578010103f7000ec0300e0080107c047000450400c03802078047000290400c04c0202c0a70008d0401100801010157
  | 7, 0, 14 => 0x8d0400c0380211c047000290400c0ec1300801700010030910380200404700010030be04c02004047000100303b04c02540047000100301104c020c0047000290400c044190080170001003170008015bc047000100300e04c1e2d0047000100301104ccd0040470001003155064020040470000c0f80e04c025500470000c044130200107c0470000c04c0b0040a07c047000100390a00801108047000100300e158010103f7
  | 7, 0, 15 => 0x100300b004461b00470007e0a4100300e0700170000c038020784607c0470001003813530015d0047000100d80e04c020c0047000100300e00911118047000100300e04c0236c0470001003013008015cc047000100300e008015c8047000100300e5c40200404700010038920080110804700000040110f402004046000100300e008010c8e77000100384004c0b004047000100300e04c0b0280470008d041570381c004047
  | 7, 1, 0 => 0x100301104c0242004700010044130080109c157000290400c03813158017000290400c038130285f7000100300e0080101176700010030020286c0103f7000100300e1600117c0470001005c1104c02004047000100300e04c565400470001004419008010b0047000100300e04c013d4047000120300e4c002004277000102081104c020040470000c0f80e04c1c0040470000c4fc130080a07c047000105d41300801108047
  | 7, 1, 1 => 0xc0441604c02004047000100301104c1e17c047000100300e04c023040470001054c0e00830118047000105e811008011180470008d0300e0080a07c0470011c0401104c0200404700010030131340207804700010030be04c0242c047000100300e04c08028047000100300e04c1c0c0047000290400c03819070017000101a40e04c020040d7000105e40c03802004047000105e00e04c02004157000100317704c02004047
  | 7, 1, 2 => 0x1003058008011b0047000100300e0080a3180470008d0400c2cc02004047000102080e04c1c0040470001003013008013500470000e044190080107c04700010030d304c0b004047000100300e0097d1180470008d0400c03863004047000100300e04c020045a700010030135f0011b004700010030130097b028047000100305906402004047000105e813008010e80470016c0305d04cc200404700010031560080a0103f7
  | 7, 1, 3 => 0x100381100801010207000100301104c02084047000100300e064026080470000e04c020784207c047000100315504d4c00404700010030e404c1c0040470008d0390c00801108047000100318100801118047000100381300911108047000100300e04d8000404700010030130097f1b0047000100301104cc2004047000100300e0080a010c87000290400c04c020286c70001005c0e04c1c0040470008d0400c0397e004897
  | 7, 1, 4 => 0x100301104c015b4047000100300e04c6a0280470000c038020c01f0103f7000120303b04c020042770008d0400c038020058470008d0400c04c0b0280470000c038020041f01020700010030020046c0103f7000100300e04c8a17c047000100318302c01118047000101a40e04c02078157000100300e04d5017c04700010030a404c4d0080470001004c0b0046c108047000100300e4280b004047000410480c03813008017
  | 7, 1, 5 => 0xdd0f80e04c0200404700010044130640b00404700010044130080a0101570008d0400c008b91b0047000100300e04d7e444047000100300e04d850c00470001003115008011b00470001003011070010103f70001057c0e04c02004047000dd2341403802004047000100300e2480b004047000100300e04cf802804700010030be04c024440470008d0300e0080107c047000100300e04c52078047000100306804c020d0047
  | 7, 1, 6 => 0x100318a04c02004047000106240c0380200404700010030130080a620047000100381104c020040d700010038130097d108047000100300e0080101000700010030e504c020280470001004419008010e804700010030130081e508047000d00400c03802028047000290400c5344f008017001870300e04c020040470008d0400c038a700404700010030d6064020040470000c038134780207c047000100300e6180117c047
  | 7, 1, 7 => 0x1060413008011080470000c038130080107c0d700010030130701e1b0047000100398e008011080470000c038024201f0103f70008d0400c03802634047000390300e0080107c047000100300e00801010c87000290400c04c020046c7000100312a038020c004700010030130088a1b0047000120300e04c560042770001003013288011b0047000100301302c0a108047000100300e008010118c7000100381362c02108047
  | 7, 1, 8 => 0x290400c55813008017001450300e51001118047000290400c0441307001700010038020044243c047000100441306408004047000100313f04c0b1fc047000100305d0080a1180470001060c1302c01108047000100315504c1c0040470001004419310020040470001055c0e04c1c028047000100300e04c01644047000100300e0092b0c0047001900400c0380263c047000290300e04c020c01f7000dd0500e04c020040d7
  | 7, 1, 9 => 0x1004413008010101570008d0300e4300b004047000100300e04cac17c047000100300e24001118047000100300e04c0b4440470008d0400c1740b004047000290400e008011184270008d0400c008010e8047001450400c04c4d004047000100301302c0a07c047000100300e0080a010327000060400c04402004047000100303d008011b0047000100300e008300c4047000100391500801648047000100300e04d48078047
  | 7, 1, 10 => 0x100300e1d4020c0047000100300e064023a0e770000c044020041f26c0470008d0400e530011080470001003013008e00e8047000100300e008016500470001003013004661b0047000100300e0080a354047000100300e428f8004047000100300e064de004047000100313f04c02538047000100300e0090d64c0470000c1741302c010102770001034c0e064020040470000c0381302c1e07c047000100313f0640b004047
  | 7, 1, 11 => 0xc0381322c0107c047000100313c03802004047000dd04011008010103f7000100501106402004047000060400c0381c0040470008d0400c038025380470000c4fc130080107c837000100319804c020280470007e0a4100300e0081e7000100300e5781e0103f7000100301104c026080470007d0300e04cb217c047000100300e04c0265c047000100319604c0117c047000100382804c020040470007e0400c03995008017
  | 7, 1, 12 => 0x290400c038190081e70000c12c130080107c047001450381351001108047000100305904c1c004047000100300e04ccd0780470001003013008ac1b00470008d0401100801108047000100300e0087f118047000100300e04d7e028897000100319904c0200404700010174130080a10804700010030b304c020280470000c4fc4904c02028047000100300e04c630280470000c0f80e04c02078047000105e81104c0b004047
  | 7, 1, 13 => 0x100300e6380b004047000100300e04c0167c0470000c0381c0041f26c0470000c0381349c0107c0470008d0400c038c40b00470001203013008011b0277001450401106402004047000100300e678020040470000c038020059d07c0470400c6700e04c020040480008d0400c0383017c047000dd0504b04c02004047000290400c038130099b7000100300e00801010327000100300e00801668047000450400c008011b0047
  | 7, 1, 14 => 0x100500e0641c004047000100300e00801354047000100300e04da30040470008d0400c0380226004700010038190080a108047000100300e0080a26c047000106880e04c02004047000105e81104c080040470001003013004b41b0047000100300e04c1c6080470007d03013008b21b0047000100300e04da100404700010031a0008011b0047000100381324001108047000100386f04c02004157000100318104c0b004047
  | 7, 1, 15 => 0x10030e404c020780470008d0400e0700110804700010031a804c02004047000101400e04c0231c047000100301703802028047000100300e04c1c69c047000105541300830108047000100300e02c0143c047000dd0500e04c02028047000100300e00801698047000102080e04c02078047001a50400c03813009a470000e100130080107c0470000c038130080a07c04700145030be04d44004047000293741004413008017
  | 7, 2, 0 => 0x100300e04cba17c047000100300e04c2c6b4047000dd040110f40200404700010030b304c02004047000100300e04ca22c8047000290400c038020283f7000100300e04dac004047000100300e170020c00470008d0400c008301b00470001003013008016ac047000100300e008013b40470000c008011186c07c047000100300e4c0020c0047000290400c0380b004467000100300e008306a8047000106a40c04c0b028047
  | 7, 2, 1 => 0x100300e04cc207804700010030110080a118047000101400e04c020c004700010031af038020040470008d0300e1240200404700010030110081e0103f7000102080e4c00200404700010030b342802004047000100305013c02004047000100315d04c0a17c047000106b813008011080470007e0400e00801108047000100380b004420103f700010030d604c1c004047000100300e04c022600d700010038130087f108047
  | 7, 2, 2 => 0x100301703802004047000290400c03858008017000100305d04c0b028047000dd0500e04c020040470000c039143280107c0470001003013008016208370000c038130080107c04700010030130080a0e8047000100301104c023a0e7700010038b700801108047000100391502c01108047000100381900801108047000100300e04c02005847000100300e008016c00470001054c1106402004047000100301104cde004047
  | 7, 2, 3 => 0x100300e0088a0103f7000100300e288010103f700013008011b04207c0470000c0390a0080107c047000100300e04c1e5b4047000290400e04c0b004427000100301302c016c80470001003013008ba1b0047000106c40e04c02004047000100300e04c6a5f40470001003013008b91b0047000000a41004419008016000100300e00801010ef700010044190080117c0470008d0400c0389e0040470008d0400c0440b004047
  | 7, 2, 4 => 0x16c0305d00801118047000100301104db5004047000100314d39402004047000100300e04c02634047000100303b04c020c0047000100300e04c026d0047000100300e0701e0103f7000290400c044130081e700010030136cc0b028047000101a413008011b01570001003025038020040470001003011064020c0047000100315504c02078047000100300e53001118047000290400c038020043f7000100381357801108047
  | 7, 2, 5 => 0x106ec1104c020040470008d0400c044080040470008d0400c02c01028047000100300e04c1c3a0e77000100300e6e8020040470001003813008306e40470000c038920080107c047000100300e005b8118047000100441300801011b77000290400c039b6008017000100300e04c1c3a404700010030135200a1b0047000100300e04c023c8047000100300e008010c8837000100300e0640b028047000100300e0700a118047
  | 7, 2, 6 => 0x100300e04c026f4047000100300e04c026f0047000101a40c04c0b0280470001003013008010e8047000100300e04c560c0047000100300e064f60040470008d040e603802004047000100300e00954118047000100304b04c0226004700010044130080a1080470001104c190080107c0470001003011008011180470000c038130080119c047000100300e04c0b16c047000290400c039150080170001003013148011b0047
  | 7, 2, 7 => 0x8d0400c4fc02028047000100300e004660103f70007e0400c0380b004047000103dc0c03802004047000290400c038130701e7000100300e04dc2004047000100300e04c0b1fc0470001004419008e8004047000100300e0641c0c0047000100d80e0080111804700010031c170002004047000100300e04c026fc04700010031be03802004047000290400c038130088a7000290400c03813288017000100305d04c0b004047
  | 7, 2, 8 => 0x7d0300e04c0271404700010038130700a1080470016c1741300801108047000100300e2dc0b004047000100300e0640b004047000100300e07001118047000100305904c02078047000100300e4d0020c03f7000290400c0383d0080170001003813530011080470000c4fc4904c02004837000000400c02c0a11804600010474170380200404700010031c400801010327000100384004c0270c047000060400c03802078047
  | 7, 2, 9 => 0xc04c0b0046c07c047000100300e04dc900404700010044130080110804700010030ee04c0201c047000100300e04dc8004047000100313404c0b0280470000c038020781f26c047000100300e008ac0103f70000c038130091107c0470001003068008010103f7000100301302c0171c04700010031c604c02004047000100304904c0b0040470001003813005b8108047000100305d04c08004047000104fc1106402004047
  | 7, 2, 10 => 0x8d0400e0081e108047000100301300801730047000100300e004b40103f70007d0300e008b20103f7000100300e064080040470000e1244004c020040470000c0384904c0202804700010030130080172c04700010031ca04c02004047000120300e0080109c3f70008d040ce03802004047000100381300954108047000290400c038130046670008d0400c2a802004047000100300e04c3017c0470001003156180010103f7
  | 7, 2, 11 => 0x290400c03813008ac7000290400c1a013008017000100301104c0b028047000100301338c730040470000c0f813008011b0047000100300e38c01118047000000401302c0a108046000100300e0080173c047001ce0400c03802004047000100314d04c0b02804700153038130083007c0470007e0a410030020046c7000100315e0046c0103f70017a044130080107c047000100300e0080173404700010044190080101c047
  | 7, 2, 12 => 0x100301104c013d4047000104740e0640b00404700010031d104c020040470001003013008301b0047000100300e04dd00280470000c0381362c0207c047000290400c064020046c7000100305d04c6a0040470000c038130097d07c0470001003013334011b004700010030e404c0117c04700010038130700110804700010030d604c02078047000100300e04d0817c04700029114100300e008017000100314d13c020c0047
  | 7, 2, 13 => 0x100301104c1c0c00470000c60c1302c0107c047000100300e008013ec047000fa0400c03802004047000100304d008010103f7000100381375001108047001d30401104c02004047000000181004402004046000290400c03813004b47000100300e04c1c5040470008d0400c0391e0080470000c0381300801748047000291f40c03813008b27000103b00c038020280470000c604130080107c0470007d0300e04ca22c8047
  | 7, 2, 14 => 0x10030d64c00200404700010038020c046108047000100300e0080175c047000100300e064f80040470008d0400c038020040d70016c0305d04c0b0040470000c758130080107c047000100315604c021ac0470001020813008011b00470000c0384904c02004047000100300e0646a0040470000c038020041f43c047000100315604c020c00470008d0400c7540200404700010030be04c1c004047000106a41104c02028047
  | 7, 2, 15 => 0xe008011081f0103f7000100300e04cde078047000100300e008ba0103f7000100301104c0b004047000100313f04c0b078047000100300e008b90103f700010030130080a76c047000100300e04c02768047000100305d04c0211c047000100441900801010157000390300e0080101027700029234100300e008307000290300e008011181f7000100300e04dd917c0470001003013009081b0047000100300e04dd8004047
  | 7, 3, 0 => 0xe454020044207c0470001055c0e2dc1c0040470001003013308011b00470001055c0e0641c004047000100300e0640211c047000103b00c03802004047000100315504c990040470000c0384924802004047000100301302c0a0102770008d0400c0380b078047001dd0381300801770047000100d80e04c0b004047000290400c04c4d008017000101a40e008010543f7000100315d0080a0103f700010030130785f1b0047
  | 7, 3, 1 => 0x1077c0e04c0200404700010038024ac011080470002903813008011081f7000103980e04c020040470008d0400c0388b004047000100300e4c0de0040470008d0400c4fc02004837000290400c03813008ba7000290400c03813008b970008d030110080107c047000100300e04dde004047000104a80e00801108047000100300e0084e118047000100301104c08004047000000400c04c0a198046000100300e148010103f7
  | 7, 3, 2 => 0x10030130200102804700010031e304c020040470000e3cc130080107c047001d30381300801788047000dd0401104c020c0047000100301100801010c87000100301c0046c0103f7000100300e0081e1180470008d0400c12c02004047000100380200431108047000100300e04de1004047000100300e04c02780e7700010030130056d1b0047000290400c574130080a7000100300e008e86a8e770001003002005420103f7
  | 7, 3, 3 => 0x10554020044610804700010038137a4011080470008d0400e1000200404700010030b3064020040470001003156070010103f7000100305904c0117c047000100300e06463004047000100300e04c027a00470000c039e70041f26c0470008d0300e0700107c047000100310903802004047000100381300801798047000100300e04de50040470008d0400c039270040470001003802005e4108047000290400c03813148017
  | 7, 3, 4 => 0x100300e07001010c87000290400c04c1c0046c70001003013008017b00470007e0300e0080107c047000100300e04cf8550047000107ac0c0380200404700010031ea04c020040470000c0380b0041f0103f70000c038130087f07c04700010038130084e108047000100301104cf8004047000100304b04c020040d7000100387500801108047000000405013c02004046000290400c04c02005427000100301104c6a004047
  | 7, 3, 5 => 0x68100300e064020040480000c038b70080107c04700010038130081e1080470000c038190080107c04700010039ef00801108047000d00400c0440200404700010030130640b0280470000c7b8020041f26c047000060400c008011b0047000100300e04c1c01c0470001003002005ed0103f7000103380e04c0200404700010038110640200404700010030aa04c02004047000100d80e04c023c4047000dd0400e04c1c0c0047
  | 7, 3, 6 => 0x290300e04c0b0041f7000100300e334010103f70000c008011b01f26c0470001055c1104c1c0040470008d0cc0c038020040470001004413009f1004047000100301104c0211c04700010031f004c0b0040470000004011064020c0046000101400e008011180470001003019008b91b0047000100312a0380b0040470000c0f80e008010103f7000100300e160020c004700010030e404c022c8047000dd0500e06402004047
  | 7, 3, 7 => 0x100300e008017d4047000090300e00801010157000000400c04c0b01c046000d00400c0381c004047000100300e02c010c4047000107d00e04c02004047001f30400c03802004327000100301100801010327000100300e0086b0103f7000100441307001010157000100300202c0a1180470008d0400c038020040470000c038135780107c047000100300e008300103f7000100300e04df2004047000100300e02d2b004047
  | 7, 3, 8 => 0x400e0641c0c0046000100303b00801118047000390400c0380200404700010030110080135404700010031d504c02004047000102080e008010103f7000100300e04c02380047000290303e03813008017000100300e454020c0047000100300e04c0b10c047000100385c00801108047000290400c0395e0043f70008d040020046c108047000101bc1104c02004157000100393000801108047000106ec1106402004047
  | 7, 3, 9 => 0x100300e1d40b004047000100300e04c8b028047000290400c03813008307000104fc4004c02004837000100300e04ca20c0047000100301302c017e4047000290400c03813334017000100305d0640b00404700010030e4008010103f7000100300e04c020040d7000107e00e04c020040470001003019008010e80470016c030130080176c047000100300e04c017dc047000100300e04c1c11c047000290400c038137d8027
  | 7, 3, 10 => 0x10038137f401108047000105e80c04c0b028047000100300e0785f0103f70008d0401106402004047000330300e04c02004277000000400c04c520280460011d038190080107c047000100301104c63004047000100300e04c90260047000100300e07001010327000000400c04c0801c046000100300e009fc0103f7000100300e04c0b13804700010030be04cc4004047000100300e04c027ec04700010045fa06402004047
  | 7, 3, 11 => 0x10031ff04c02028047000290400c038130090870001004c020043a5080470000c038130700a07c047000100300e308010103f7000100300e04c0b078047000100300e07001354047000290408203813008017000100300e0f4020c0047000100300e04ce817ce77000100300e7f8020040470001004c0202c0a1080470000c038135300107c04700010030b304c02550047000100381953001108047000100300e15801118047
  | 7, 3, 12 => 0xc038130095407c047000290400c038130785f700010030020786c0103f7000100301704402004047000000400c04c4d0b0046000dd0501104c02004047000100300e0643017c047068100301104c02004048000100ec1300801108047000100300e04d510040470000c044130080107c047000100441900801108047002000400c0380200404700010030110080126c0470000c03813005b807c047000290400c39013008017
  | 7, 3, 13 => 0x8d0300e0081e07c047000100300e450134780470001003013008e81b0e77000100300e04c0807804700036038130080107c0470008d0400c038024440470001003155008010103f7000100301300801804047000105541302c0110804700010030135f80b028047000100300e064c40b004700010030d604c021f00470001003013378011b0047000100301313c0b028047000100313f04c0200483700010030b304c1c004047
  | 7, 3, 14 => 0x10030134cc02004047000000301302c0a07c046000100306804ccd00404700010038131580110804700010031560081e0103f700010044190080107c047000100300e1700b004047000290400c038133080170008d0400c02c011b0047000100304b04c02004047000100300e06402260047000100301129002434047000100300e4c00b004047000100302e03802004047000100300e02c016a8047000290400c044020043f7
  | 7, 3, 15 => 0x290400c04c020786c70000c0384904c021fc04700010030170381c004047000100441900944004047000dd0500e04c1c0040470001004413008010100d7000100301302c0a0108370000c038130700107c047000100300e810020040470001003013008b9508047000100381907001108047000100315545402004047000100320304c0b004047000100300e0700126c047000100301150002004047002020400c03802004047
  | 7, 4, 0 => 0x1003002004461b0047000100300e2901c434047000100305916002004047000100300e00801818047000290400c0381c0043f70001003934008011083f7000290400c55413008017000b10a4100300e008017000100300e450ca028047000101400e04c0b004047000100384004c020040470001003013070b91b0047000100320504c020040470008d0417a04402004047000100313f24802004837000100300e0081e010c87
  | 7, 4, 1 => 0x10044130081e0101570001003011070011180470008d0400c60c0b0040470001004413530011080470001003059008010103f7000100300e04cf80780470008d0400c60402004047000100381325c01108047000122080e04c02004277000100300e04c6a0780470008d0400c71002004047000100300e58c020040470000c0384906402004047000105586104c02004047000100300e04d482e40470008d0400c0398b008047
  | 7, 4, 2 => 0x29018100300e0080170000c8300e04c020040470000c03a0b0080107c047000100300e00830828047001680400c03802004047000100301104c028240470001003013070010e8047000d00400c03802078047000dd040b304c020040470016c0400c04c0b028047000100303b04c0b004047000100381300801820047002070400c3940200404700010038402480200404700010038132640110804700010030110640b004047
  | 7, 4, 3 => 0x100300e04c1c538047000dd0401703802004047000100301104c02260047000100300e0081e010327000100320d04c02028047000690f80e04c020041570000c4a80e0080107c0470001004c020046c108047000100301106408004047000100301902c01028047000290400c16413008017000100301104cc40b00470007d0300e04d050080470001055c0e04c1c078047000105344f00801108047000100301104c3017c047
  | 7, 4, 4 => 0x100300e0081e3540470000c038020043107c047000100300e4d00b0043f70008d5140c039440040470002983c100300e008017000105581300801108047000100441307001108047000100306104c020040470001054c0e04c8b0c0047000103b81106402004047000101400e04c6a004047000100300e04c018380470001003811008010c40470000c038024ac0107c04700010030d6008010103f7000290300e0080107c9b7
  | 7, 4, 5 => 0xc5344904c020040470000c038131d80107c047000105e81104d270040470001017411064020040470000c038138440107c0470007d0400c04c0b028047000290400c4f80e008017000100d80e0f002004047000292341003802004427000100301302c0a1b0047000100300e04c520c0047000100321004c02004047000100300e46c02004047000100317504c02004047000100300e04c02464047000100301302c011fc047
  | 7, 4, 6 => 0x1085c1104c020040470001003013070301b0047000100313f02c010103f7000108580e04c02004047000100312a1740b0040470000c038130084e07c047000dd04013008010e8047000100321504c020040470000c038750080107c047000290400c3581300801700010030b304c020780470000c1241104c02004047000100301302c01850047000100301300a131b0047000105541300801848047000dd0401100801118047
  | 7, 4, 7 => 0x103b00c04402004047000100300e04e1a004047000100301302c011b0047000100301703802078047000dd0500e04c020780470000c1241300801028047000100318104c020280470000c038130081e07c047000100300e86402004047000100314d13c0b00404700010038190081e1080470008d0400c038021fc047000100300e0081e26c047000100300e008e80fce770000c0381300801860277000100300e378010103f7
  | 7, 4, 8 => 0x290400c03813378017000100300e00801878047000100300e00801874047000330401104c02004047000100303b04c024b8047000290400c038020783f70001003861008010103f7000290400c4fc1302c01700010030130080187004700010038130080186c047000100318304c0b02804700010554130086d1080470000c5e00e04c02004277000101a4110640200404700010044cb04c020040470000c0384904c1c004047
  | 7, 4, 9 => 0xc0385c0080107c0470008d030020046c07c04700029234100300e02c017000100300e578300103f70000c039300080107c0470001003013020011b00470000004019008010e8046000100380b00446108047000100300e50002078047001520a41004413008017000100300e0651e0080470001003813530431080470001003811170020040470015504c020044207c047000105e81104c02004047000100315604c0b004047
  | 7, 4, 10 => 0x10030130081e0e80470001003013888011b004700010030134300b028047000100381900801884047000100453406402004047000000304904c0b004046000100300e064020040d700010031c404c02004047000108801300801108047000101a40e0641c004047000103b00c0381c004047000100304004c0b00404700010030110081e1180470021f0400c04c0b02804700010030130080b11c0470008d0400c0395e004047
  | 7, 4, 11 => 0x290400c0380200446700010038135301e108047000100300e0088a1180470013a0305d04c0200404700010031d604c02004047001450300e04d44028047000820f80e04c02004047000100300e0080143c047000390400c0395e00404700050038130080107c04700010030130080188c04700010030020046c010c8700010030b304c023d004700012030d604c02004277000100305d04c0b078047000100318104c02004047
  | 7, 4, 12 => 0x10038130704310804700000040170440200404600010030131a8011b0047000100300e04c0189c047000100301104c1c01c047000100313f04c1c028047000100300e04c9002804700010030135201e1b0047000100313f04c021fc837000100300e0640b078047000100314d13c6a004047000105341106402004047000100300e0701e118047000290400c0381300a267002250400c03802004047002240300e04c02004047
  | 7, 4, 13 => 0xdd0401104c0b0040470016c2340c17402004047000108a80e04c02004047000100300e04c73004047000100313f064020048370001003229038020040470000c0ec130080107c047000100300e04c028a004700010044130081e1080470000c044190080107c0470008d0400c0394c004047000100441900801010e77000100301b04c020040470001003802004420103f700010030133e0011b0047000100300e04d2716c047
  | 7, 4, 14 => 0x100384004c021fc047000100300e004661180470008d0400c03a2c0040470008d0400c04402004047000100304b06402004047000100441900801028047000060480c03802004047000100391500801108047000120300e04cde0042770008d0400c038016e0047000100301100801010207000104740c04c0b028047000d00400c008011b00470001003813008018ac047000100300e0648b0040470008d0400c0381c028047
  | 7, 4, 15 => 0xdd0401104c0800404700010038130701e1080470008d04036038020040470000c038190700107c047000100322f04c02004047000100301104d1e008047000100322e04c02004047000100300e06527004047000290400e04c0200442700010038130088a1080470001055c13070011b00470000c038131580107c04700000040170381c004046000100300e02c0a0103f700010038110641c004047000108b40e06402004047
  | 7, 5, 0 => 0x100383d00801108047000100300e8c0020040470000c0391a04c02004277000100301104c020040d7000100306800801118047000100300e0700101020700000234100300b028046000100300e04c305b4047000360381300801010277000100300e2dc0202804700010038f304c02004047000390400c04402004047000100384006402004047000100301104c0238004700010030020046c01032700010030cf04c02004047
  | 7, 5, 1 => 0x1104c020041f77004700000040110640b0040460000c0384904c02078047000100300e04d5e028047000290400c0381302c0a7000120300e008011182770000c0381379c0107c0470001003002004d51b0047000100302404c0b004047000100300e04c020a80470008d0400c0381c004047000100441900801010277000290400c2440e0080170000c039340080107c3f7000100300e070300103f700010038194ec02004047
  | 7, 5, 2 => 0x100302404c08004047000107040e064020040470000c7b8130080107c047000108c81104c02004047000100300e04c1c0040d7000100d80e04c02004277000100300e600010103f7000100301104c0b078047000390400c0381c0040470001003013008018c40470007e0400c03802004047000100381300466108047000100300e02c010103f7000100300e004b4118047000104c80c03802004047000100313f04c02004647
  | 7, 5, 3 => 0x1003013520018d804700010030138d4020040470000c5344f0080107c047000100300e020010103f7000450400e008011080470001003013008018d0047000100301104c8b004047000101a01300801108047000103b00c03802078047000100311a04c0b004047000100300e2910d17c0470000004011064080040460003e0381300801010157001520423303813008017000100300e4540b004047000290400c03813070307
  | 7, 5, 4 => 0x1003813004b4108047000100323804c020040470001003017008011b0047000000406104c02004046000100300e04c018dc047000dd05013008011b00470001203813008011082770000c04c020046c07c047000290400c0381302c017000100301104c08078047000100304d0080111804700010064020046c10804700010030020046c26c047000100300e04c0b540047000100300e248021fc047000100305904c020c0047
  | 7, 5, 5 => 0x100300e0f40b00404700010030a40090d1b0047000100300e008b9118047000100f80e04c020041570000c558130080107c047000100306f04c0b004047000100300e04c023a23c7000100300e04c0a6e00470000c044130700107c047000100300e008018ec3f7000290400c008011b03f7000820500e04c02004047000100301104d27004047000100300e04c020063a7000100323904c020040470013a0401106402004047
  | 7, 5, 6 => 0x100300e04d050b0047000101a40e008011181570001003140008011b004700010044138fc02004047000292340c038020041f7000100300e005910103f7000290400c03813020017000100300e8f8020040470000e008011184207c047000101001104c020040470008d0400c03802005237000100313f04c1c0048370001003013009b41b004700014038130080109c157000105344004c020040470023d0400c4fc13008017
  | 7, 5, 7 => 0x1003013009bd1b004700029041890300e008017000100306f04c080040470001004c4d00801108047000100300e04e46004047000100300e91402004047000100300e3e0010103f7000100300e1a8010103f7000109100e04c02004047000100324304c02004047000100304b04c1c004047000290400c558020043f7000100300e04c02908047000100300e9040200404700010030a404c0b0280470008d0300e90002004047
  | 7, 5, 8 => 0x10208d604c02004047000100300e04c016e0047000100306804c0b004047000100300200446508047000100441317002004047000100384004c1c004047000100300e04c1c0280470001003811064020780470016c0305d04c02004047000100324804c02004047000101001300801028047000100300e04d4c0040470001004402004040543f70000c03a470080107c047000290400c03802004c870000c1241300801010837
  | 7, 5, 9 => 0x290400c038133e0017000100300e04c9817c0470001055c0e070010103f700010030131340b028047000290400c038131a8017000100301902c011b0047000100301104c02004047000100301c004461b00470008d0400c038029280470000c038190081e07c0470001003813008b9108047000450400c0380b0040470008d0400c038021380470001004d4c0046c108047000100300e00801012497000100300e06402444047
  | 7, 5, 10 => 0x100300e934010103f70016c0304904c02004047000d00a4100300e008017000105e81106402004047000100300e04ccd3a4047000dd044130080107c0470008d0400c03802078047000109301300801108047000100301142802004047000100d80e04c02004047000290401104c02004157000100300e0081e0102070001005c0e008010c004700010044130080192c047000101300e04c02004047000120300e04c0b004277
  | 7, 5, 11 => 0x100300e04c020780d70000c038020041f0124f7000102080e04cde0040470008d0415500801108047000390400c038020780470001004c02005421080470002904157038130700170001003013008981b00470000c0390c0080143c0470001003011248020040470000c0380b0044607c047000100324e04c0b00404700010030133102c1b00470001004419008010106e7000000404004c0b004046000000400c04c0b028046
  | 7, 5, 12 => 0x100381300801494047000101413f04c0200404700010038131d00200404700010030b3008010103f70000c0f80e0080111804700010031830640b00404700010030131340b0040470000603014038020040470001004c1c0046c108047000100300e4281c004047000100300e18802004047000290400c03802004327000100300e94c02004047000109480e06402004047000100300e04e51008047000109400e04c02004047
  | 7, 5, 13 => 0x100325804c020040470000c12413008011b0047000100301302c0a0103f700010044130641c0040470008d0300e95c020040470008d040500380200404700000044190080107c046000100300e04c0b2e4047000100325604c02004047000100381319401108047000290400c03802004d57000100300e2481c004047000290400c038eb008017000100325503802004047000100300e33401118047002540305d04c0b004047
  | 7, 5, 14 => 0x109680c0380200404700010030022e46c0103f7000290400c2cc130080170000c044130081e07c047000102080e008011180470008d0301143002004047000000401100801010206000dd0500e008010103f7000101a40e04c0b004157000100301104c024440470008d03259038020040470000c038020041f0103f7000100386806402004047000100441900801010837000102088504c020040470000e04c0b0044207c047
  | 7, 5, 15 => 0x8d0400c03a5d0040470001003813334011080470001003802004420125c7000100300e008f20103f7000103b00c008011b0047000100300e0785f1180470008d0400c0ec02004047000100304b04c02078047000100312a03802004047001450300e065440040470003e0381300801108047000100325b04c020040470000c039150080107c0470007e0a4100380200442700010030e400801118047000100313f04c02078837
  | 7, 6, 0 => 0x290400c04c022e46c7001450400c038134780470021f0305d04c020040470000c0381300a5f978047000000401104c020040d60008d0300e4301c004047000290400c05c0e0080170000c0ec1300801010277000293741403813008017000100300e04d27078047000290300e04c020041f70000c038130088a07c047000100301302c01508047000290400e06402004427000290400c038020049b7000100300e04c02005237
  | 7, 6, 1 => 0xc0d80e04c02004277000100300e00801012617000dd0500e0f4020040470000c03813008019800470000c0383d0080107c047000100300e00801790047000290400c038a40090d7000100305d02c010103f70008d0400c03856004047000100384004c0207804700010030020043a0103f7000dd0401104c0226004700010038110f402004047000100301104d8b0080470016c0401106402004047000100300e30801118047
  | 7, 6, 2 => 0x290400c04402004467000100300e064021fc047000100300e17127004047000100315500801118047000100300e04de9004047000100301302c0198c047000100394c004420103f7000100326204c02004047000290400c039400080170001054c0e04c1c0c0047000100300e04c0241804700010030110080143c047000103901300801108047000100301313401010897000105e81104c1c0040470001003002078461b0047
  | 7, 6, 3 => 0x100322904402004047000100300e0700143c0470000c0f80e04c0b0040470001050c0e064020040470007e0a4100300e02c0170001003813308011080470001004402004420103f7000100300e6381c004047000100391553001108047000290400c1741302c017000290400c04c020043a7000100300e990020280470000c038130046607c047000100300e04c1c5f404700010038130785f108047000090400c03802004047
  | 7, 6, 4 => 0x1004c020786c108047000100300e428020780470000c064020046c07c047000290400c0381902c017000290400c0381c0044670001004515008011080470000c0f80e04c02004157000100326704c1c004047000450300e0080107c047000290400e04d4c004427000000400c04c63028046000100300e3102c0103f70000c1a0130080107c047002660300e04c02004047000100300e008010126570001004419008011b0047
  | 7, 6, 5 => 0x100441306402078047000102080e04c0b004047000100300e008019a00470008d0400c008011b0047000100300e4c002004047000dd0e40c03802004047000109381104c02004047000100300e2480207804700010030d604cde004047000100381c004420103f7000290401104c0200442700010030020046c0102070000c03813004b407c047000105541300801108047001450301104d44004047000100300e008980103f7
  | 7, 6, 6 => 0x390400c008011b00470001060c11064020040470000c03849008010103f70008d0400c55802004047000100391506402004047000100326a04c0b028047000100305d04c1c028047000290400c0381300898700010100130080101083700010030e404c023a00470001003013478021b0047000102080e04c02004157000100326904c02004047000100300e00912004047000290400c038133102c7000100300e4a013310047
  | 7, 6, 7 => 0x109b00e04c020040470016c0305d064020040470007e0400c04402004047000100300e0f402260047000101a4b304c02004157000100301102c010103f70001003013009fb1b0047000060400e00801108047000100300e0654c004047000100315d04c63028047000100300e04e6b0b00470000c04c4d0080107c0470001003013008011b00d7000100300e04c020e0047000101400e04c02004047000dd0400c04c0b028047
  | 7, 6, 8 => 0x10030112dc02004047000290300e124130080170000c17413008010106470001003011064020040470008d0300e430020780470000c03813008b907c047000100300e04c1c16c047000100381300a6f108047000109b81104c02004047000107041106402004047000100300e064016e0047018100300e00801010e780001003a6d0080110804700010030d600801118047000390400c55802004047000100300e0641c028047
  | 7, 6, 9 => 0x100441300801508047000100300e9cc01010327000000400c0640b028046000105e81104c02078047000290400c0441302c017000100d80e064020040470001004413008019c8047000120400c03802004327000100315504c0b0040470001003011020010103f70000c03813008019c670700069038130080107c157000100300e04cf80c00470016c0404004c02004047000100303b04c020040470000e008011081f26c047
  | 7, 6, 10 => 0x100442406402004047000060400c0380b004047000100327504c02004047000100301349c011b00470001003813070300101570000c6601302c0107c047000290400c04413020017000100300e008e8118e770000c04c020054207c0470001035813008011080470001003813009f10c0047000dd2341004402004047000100300e37801118047000100300e04e7400404700029040ec0300e008017000100313f02c01118047
  | 7, 6, 11 => 0xc0380b0041f26c047000100301104c1c02804700010030133104d0b00470000c0f8b304c020040470001003013520b91b0047000100301104d4c0040470008d9dc0c03802004047000290400c038020784670000c03813008b29d8047000dd0401104c020040d70000c03813280020040470001004413008017700470001010013008011b0047000104741106402004047000100300e0081e43c047000105e81117002004047
  | 7, 6, 12 => 0x290400e04419008017000100d81104c02004047000100300e04cde5040470007e0a40c038020041f700010039150081e1080470008d0400e02c01108047000100300e04e790080470001003813008e8108e7700010044130f4020040470001003013008017e6787000100301302c01228047000100381337801108047000100300e04c630c0047000100300e04c0b6080470001003802078420103f7000104fc1302c01108047
  | 7, 6, 13 => 0xd80e04c02004276000100300e008010343f7000290400c03802004207000101bc1106402004047000290400c7c01302c017000100327c04c02004047000100310a008011b0047000290400e04c02078427000290300e064020041f700010030d604c0b0040470027b0300e04c02004047000100300e478020103f70000c038133340107c047000100327a04c020040470008d0400c044020780470001003013008011b0047
  | 7, 6, 14 => 0x7e0400c038020780470013a0302404c020040470000c038130785f07c047000290e4100300e0080170001004413008010127f7000290400c03813478027000100327e04c020040470000c390130080107c047000290400c04c0b028047000100300e2840200404700082038130080107c0470001003092008011b004700029234100300e0080170027d0400c7c013008017000100380200446108047000100300304c02004047
  | 7, 6, 15 => 0x10044a406402004047000100300e0f4020040d70001003002006010103f70016c0312a17402004047000100313f0080120c3f7000100300e06402078047000100396a00801108047000000f80e04c020041560001003a8104c02004047000450300e0080143c0470000c044020041f0103f7000100300e1608b004047000100300e15002004047000100300e04c0b3a40470000c038020041fa00047000100300e02c0a118047
  | 7, 7, 0 => 0x100300e49c010103f70000c554130080107c0470008d0400c1a00200404700010030c504c02004047002840305d04c02004047000105541900801108047000100304f00801a0c047000dd0401104c02004047000100312a044020040470000c04c020786c07c047000105541104c020040470008d0310c008011b0047000100304b008010103f7000100300e07030118047000100328204c02004047000100300e04d3b0b0047
  | 7, 7, 1 => 0x290400c12c13008017000100300e04c02a20047000100300e04c02a1c0470008d0400c038012d00470001003011008010c4047000100300e04e860040470001003840008010103f70008d0480c038020042770001003205008010103f7000100381302c0a1080470007e0400c038020043f7000101405d04c02004047000100301104c02a1404700010030110092b004047000290301104c020041f7000100300e04d4c10c047
  | 7, 7, 2 => 0x100300e04d4c078047000060300e0080107c04700010030111d402004047000100313f04c02004a37000100381307030108047000100300e02001118047000290400c0381349c017002020a4100300e008017000060400e04402004047000104740e06402078047000101400e06402004047000100301362c021b00470001055861008010103f7000102cc1300801010157000100390e04c1c0040470000ca240e04c02004047
  | 7, 7, 3 => 0x100328b04c0b004047000105541353001108047000100301104c02078047000100303b06402004047000290400c008011186c70001005c0e008010101570008d0400c134020040470028a0400c03802004047000100d80e1d402004047000100300e04cc25380470016c0305d04c0207804700010030020046c43c047000000401106402004046000100300e04c025fc047000290400e10013008017000100304b0f402004047
  | 7, 7, 4 => 0x1003061008010103f7000100300e04c02a34047000100300e04c0a1980470001403813008010100d7000100300e06456004047000100300e04c02a300470008d038020044207c047000108a813008011b0047000100381302001108047000101a40e008010542070008d0400c038022e404700010030be04c0b004047000100d80e04c02078047000100300e45402004047000100300e0080103472700010008011b0420103f7
  | 7, 7, 5 => 0x100384012002004047000100329004c0b004047000100380200442010c870002904013008011b0427000290400c0390a0080170000c358130080107c0470001004c020043a010157000100301117002004047000100328f04c0200404700010030114c0020040470001055802004420103f7000290400c03813008017000100440200446010157000100300ea380200404700010454020046c1080470008d0406903802004157
  | 7, 7, 6 => 0x10a541104c020040470000c038020781f0103f7000100300e04c02a50047000100300e04d7e0063b7000100301300801a4c047000101400e13c02004047000290401104c1900801700010030135ec0b0280470001003230008011b0047000290400c03892008017000100500e04c020040d70008d0400c00801508047000101401104c020040470000c1280e12402004047000100300e04c02a48047000100300ea4402004047
  | 7, 7, 7 => 0x105e811008010103f700010030b300801118047000100d83b04c020040470001003019008011b004700010030020046ca58047000100306804c02004047000060300e174020040470000c03813008e807ce77000100300e04c020048770400c0dc0e04c020040480007e0400c008011b0047000100306f04c020046e70000c038133780107c047000d00400e008011080470011c0406903813008017000100308603802004047
  | 7, 7, 8 => 0x100300e0081e0c4047000100301302c0a1180470008d0303e03802004047000000240c03802004046000100300e0092b078047000290300e04c020781f700010a601104c02004047000292340c0390c008017000100380200442010327000100300e04c012d0047000100301104c56004047000100311a04c02004837000290400c03813a5c017000120300e04c02004277000120400c04c0b028047000100312a03802078047
  | 7, 7, 9 => 0xc3585d04c02004047000100301313402004047000100300e1d402078047000100300e04c0801c047000100329b04c02004047000100301300801a68047000100306f04c0200483700010030022e4461b004700010030114d0020043f7000290417a04413008017000100300e00801a643f7000dd0500e008011180470001003802004d51080470000c038020044607c0470008d0400c038cd004047000100d80e04c56004047
  | 7, 7, 10 => 0x1004413020010101570000e04c020044207c04700010030130700a1b00470001003002004460e804700010038020044226c0470008d0400c0381e17c047000100300e04c022e4047000290400c038020050f70001003013530011b00470029e0401703802004047000100300ea74020040470029c0401104c020040470001047419008011b00470008d0400c4e0020040470008d0408203802004047000102cc1300801108047
  | 7, 7, 11 => 0x4011008010c404600010554130081e108047000100394c00446108047000290400e008011083f7000100300e008010c8157000060401104c02004047000100324c04c02004047000dd04011064020040470001004c022e46c1080470000c03a9f0080126c047000100300e04c4d0b0047000101a40e04c020041570000c3584904c020040470001005c0e00801108047000330500e04c02004047000102080e04c020040d7
  | 7, 7, 12 => 0x292341003011008017000100301300801a840470001004402004461080470008d0400c55402004047000100301300801508047000290400e454020044270001003813008011e004700010046a0064020040470000c0381302c0a07c047000100300e170020780470008d0400c0081e1b0047000100300e4c002078047000100300e009aa078047000100d813008011b0047000101a40e42802004157000100322f008010103f7
  | 7, 7, 13 => 0x100301106402078047000102080e23c02004047000dd0381300801490047000100303b1d402004047000100381300801a8c1570001003813008013fc0470000c038130703007c04700010030130b402004047000101400e04c02078047000100300e3102c118047000100d80304c020040470000c1741300801a88047000100318104c022b00470001004413008016480470001004c020043a108047000100318104c02178047
  | 7, 7, 14 => 0x100300e008010125c7000100381300801a980470000004011170020040460000c038130200107c04700010031c113c02004047000100301300801a9404700010038133102c1080470000c0f80e04c020040470000c03849008011180470000004061008010103f60007e0a4100300e00801700010030133100b0280470000c008011b01f0103f7000100380200442a90047000100303b04c020780470001003013008017b4047
  | 7, 7, 15 => 0x100313804c02004047000100309c04c02004047002a9030130080171c047000102080e04c0200404700010032a804c0200404700010030024ac011b00470000c038020041f010c870002903013008011b01f7000100301300801a9c04700010038135301c004047000100300e04cc20280470000c0500e04c020040d7000100312a008011b00470000c0f80e428020040470000c558020041f0103f7000290400c03819008017
  | 7, 8, 0 => 0xd00300e0080107c047000290411d0381900801700010032aa04c020040470001003011008010103f70001003075008011b00470001104c020041f0101570000c0381604c02004047000100300e04c1e17c0470016c0305d008010103f70001003013020010e80470000e12413008011080470001003011020011180470008d0400c358020040470001014011064020040470001003002004311b0047000100301404c0b028047
  | 7, 8, 1 => 0x100441302001108047000000400c02c0a0103f60000c038130080124c047000120300e064020042770002904011064020040470001050c19008011b0047000295b00c1741300801700010038130641c0c0047000100301145402004047000103b00e00801108047000100d80e008010103f7002ac0400c03802004047002ab0400c03813008017000100306806402004047000000400c04c73004046000100304a03802004047
  | 7, 8, 2 => 0x100300e00801012ae7000100301913402004047000100300e008011903f7000000a4100301302c0a6000100305c008011b004700010030110f4020040470001003130008011b00470000c6601300801ab40470000c03802004d507c0470002904036038130080170001003819008010e8047000100381900801848047000290400c044130080170000c038020041f010327000100315504c02004047000b10400c03802004047
  | 7, 8, 3 => 0x100381300801ac9b770000e064020044207c0470000c038020041f26c047000100300e04c521fc047000100300e00801010bb7000100300e008011180d70001005c0e04402004047002b10400c03802004047002b0abc0c0381300801700014038130080192c047000100300e9b4020040470001014013008011b0047000060400c03802004047000105345013c020040470000c2cc130080107c047000104746806402004047
  | 7, 8, 4 => 0x2b30400c038020040470008d0400e00801108047000290300e0080107c3f7000120301104c02004277000060401106402004047000290400c960130080170001003802004420102070020f0400c03802004047000450400c044020040470000c05c0e0080107c047000101a40e06402004157
  | 8, 0, 0 => 0x100300e45013510010120000400c4fc0e04c1c004048000100300e04eb5008010120000400e04c0210c01108048000100301104c02004070120000400c4fc1300801028048000000400c3581300801011c000400c03ab404c02004048000100300e04c02006710120000300e04c0202c0107c0480008d0400c038020040439e0000400c038020041e118048000106a40c03813008010120000400c0500e04c020780480001003013008011186c012000234100300e04402004048
  | 8, 0, 1 => 0x1450400c03813310010120000400c0385d04c020040480008d0400c0380240001012000040690300e04c02028048000100300e29002004460120000411d0300e04c0b004048000dd0400c03813008300120005b00c038130080107c0480008d0400c038020040a0120000400c0395e008010103f8000100300e04c0200404ade0000400c3b80e04c02004048000100300e04c02006b6012000514100300e04c020780480008d0400c038020050f0120000400c038136cc02028048
  | 8, 0, 2 => 0x100300e008010c0040fe0000008d0400c0380b004047002b80400c0381307001012000000100300e04c023a0e77000100301104c02004040560000400c038136cc020040480008d0400c038020040409e000000100300e04c023a4047000000400c04c0117c6c011c00000100300e04cde004047000000400c0380202846011c00041570301104c02004048000100381300801078420120000400c04c020042c1b0048000000400c03802078040fdc00000100313f04c0b004047
  | 8, 0, 3 => 0x7d0300e04c020041f012000041570300e04c1c004048000100300e04c027c4010120000400e2901300801108048000101a40c0381300801012000000290400c038130081e7000100300e04c020785f0120000400c03813478020040480000c03813008011b01f012000000100300e064020c0047000100300eae413008010120000400c0381341402004048000100300e4d0130080a0120000400c038130080171c048000100300e1241300801012000041530300e04c02078048
  | 8, 0, 4 => 0x100300e45013008300120000400c0381300abd004048000100300e04ebc008010120000400c0381104c0202804800010031bb038190080101200000010038130080a1080470016c0400c038130094e0120000400c5340e04c02028048000290400c03813008010c20000400c03abb04c020c004800010032ba0381300801012000000100300e00801118047000101a40c0390a008010120000300e04c020041f010898000100300e04c1c004040560000400e04c0200442788048
  | 8, 0, 5 => 0x100314d03813008010120000400c04cc4008011b0048000100300eb041300801012000b00100300e04c020040480016c0300e17413008010120000400c0381300801a8c0480008d0400c038190080101200003183038130080107c048000120400c03802004040fe000afc100300e04c02004048000100300e04c023a01e0120000400c0381302c01078048000100300e7e819008010120000400e04c0200442af8048000100300e4d013008010120000400c038133100117c048
  | 8, 0, 6 => 0x100300e04c020280409e0000300e04d0c0080107c04800029048100300e04c020060003740c0500e04c02004048000100300e04c02005e00120000400c038a404c023a0048000120400c03813009500120000400c0398e04c02004048000100300e008e8005aa0120000400c0381900801108048000100300e2901302c010120000400c5740e00801118048000100300e04413008010120000400c4fc0e04c02078048000000400e04c0200442011c00042c20300e04c02004048
  | 8, 0, 7 => 0x400c0381307030011c000400c038020042c0103f80008d0417a0300e008010120000a4100300e04c020c0048000100300e06402510010120000400e04c02004420103f8000100300e04c02004040360000400c05013008011b0048000100300e064020041f0120000a4100300e04c02004468000100300e04c0200404b0e000000100300e04c0b028047001450400c038130045f0120000400c038130080143c048000000400c2f81300801011c00000100301104c020c0047
  | 8, 0, 8 => 0x8d0400c0384f008010120000400c0392804c02004048000100300e04c02078040560000400c03813530011080480001055c0c038130081e012000000100300e04c0b00404700010032c40381300801012000234100301104c020040480011d0300e04c020041f0120000400c0381300801010278000100391504c02004420120000400c03813008019d8048000100300e5c013008010120000400c0381300801ac8048001450400c04c020046c0120000415d0381300801108048
  | 8, 0, 9 => 0x8d0400c038020040420e0000415303013008011b0048000100300e7c013008010120000400c0381300801b18048000000400c55802004040fdc00234100300e04c1c004048000002340c038020041f011c00000100300e04c08004047000100301104c02004420120000400c4fc1300801010838000100300e04c02006830120000400c0381306402028048000000400c008011b0040fdc000400c038130081e012c580008d0400c0397e008010120000a4100300e04c020042c8
  | 8, 0, 10 => 0x400c038131a801011c005b0100313f04c02004048000100301104c02510010120000400c038133a00117c048000100300e04c1c004420120000400c5740e04c0b0040480013a0400c03813008010120000400c0381300801b1c048000000400c0380200404321c001f8100300e04c02004048000000a41003013008011b1c000400c044130080107c04800010030130080117c6c0120000400c0381302c010103f8000100300e04cde008010120000400c5340e04c025f4048
  | 8, 0, 11 => 0x100300e04c02b20010120000a410abc0c0381300801800000340100300e00801011c000300e04c020041e07c048000105e80c038130080a012000000100441300801010157000100300e04c1c0041f0120000400c04413008ca004048000dd0400c03802004460120005b08d0400c03802004048000100300e008012c846012000000100300e04cf8004047000105e80c0381349c010120000400c03813008017e4048000100300e17419008010120000400c038c4008010103f8
  | 8, 0, 12 => 0x100300e04d8b00801012000041550381300801108048000100300e04d7e0080a0120000400c0381313c020280480000c038a404c020041f012000000100300e00801010327000100313f04c020046c012000040690300e06402004048000100300e04ec9008010120000400c038cb04c02004048000100301403802004040fe0000001055c0e04c1c004047000000400c0381300847011c000a4100300e04cc40080180001085c0c03813008010120000400c04c023a0011b0048
  | 8, 0, 13 => 0x10030ee04413008010120000400c03813008010106e80008d1f4100300e00801012000548290400c03813008018000000300e04c020281f011c00000100300e00801354047001450400c03802004040fe000042cb0300e04c020040480008d0400c038020046c0120000417a0300e04c020040480000c038130080107e5e0120000400c038139ac02004048000330400c038130080101200037410038130080110804800010b280c03813008010120000400e04c02004b2108048
  | 8, 0, 14 => 0x1054c0c03858008010120000400c038135f8020040480008d0400c038130081e0120000400c038130080b02804800029514100300e04c0200600081c8d0400c03802004048000100300e04c0207acc0120000400c1741104c02004048002b00400c03813008010120100300e04c020042c010159000000400c2cc1300801011c000400c5345d04c02004048000100300e4d01900801012000000100300e04c63004047000100300e04c020280420e0000a4100301403813008018
  | 8, 0, 15 => 0x100300e064020040439e0000400c0381300801010838000000400c04c022e46c011c000400c17413008010280480016c0400c038130080a0120000400c0383b04c020040480001054c0c03802004040fe00000010030170380200404700000374140381300801011c00068100300e04c02004048000100300e04419008010120000000c038130080107c0470008d0400c60c0e00801012000000100381900801108047000000400c038020049b011c000400c5340e06402004048
  | 8, 1, 0 => 0x101a40c03813009540120000400c5740e04c63004048000290400c8cc0e04c02006000040690301104c02004048000000400c038a40090d011c00374100300e04c0b004048000000a4100300e008010fdc000400c0381302c012c8048000100300e0080117c040fe000048100300e04c020c00480001003013008011b0040560000400c03a6a04c0b004048000100300e04c02078420120000400c0385d04c1c004048000100300e04c02070300120000400cb340e04c02004048
  | 8, 1, 1 => 0x100300e04c025101e0120000300e04c020041f0103f8000000400c1741302c01011c000a4100300e04c020045f8000000400c04c020043a011c000a4100300e04d95008018000100300eb3813008010120000400c04cc413402004048000000400c0440200446011c000a41054c0c03813008018000100300e04c020781f012000234100300e43002004048000100300e04c020c0460120000400c0381900801028048000000400c0394000801011c00694290400c03813008018
  | 8, 1, 2 => 0x100312a0381300801012000000100300e0640b004047000000400c0381c00446011c100300e04cc400801010159000100300e04c023281e0120000a4100300e00801118048000000400e04d4c00442011c001f4100300e04c02028048000100300e064020040409e0000400c038023a0010103f8000100300e04c020286c0120000400c038130080188404800010030114d013008010120000400c0381300801a64048000101a40c03813070010120005b0100300e04c02004048
  | 8, 1, 3 => 0x100300e04c02006d10120000a4100300e04c023a0018000100300e4d01307001012000000100300e04c3017c047000108c80c0381300801012000234104740c03802004048000000401104c0200442011c000400c5341104c0200404800010032d003813008010120000400c4fc0e008010103f8000100300e04c0200404b3e0000400c4a80e17402004048000100300e04c0202804226000000100300e04c02538047000100300e04c02006140120000300e04c020041f770048
  | 8, 1, 4 => 0x100322d0381300801012000950100300e04c0b004048000000400e04c1c00442011c000400c5340e04c1c004048000100301104c020040a0120000a4100313f03813008018000100300e04c02004049e20000a41003813008011080480007d0400c0381300801012000000100300e04c02260047001f3234100300e008010120000400c03813008011b0048000100300e4501302c010120000400c5340e13c02004048000000400c038133102c011c000400c0441300801010e78
  | 8, 1, 5 => 0x100300e04d3b00801012000b48100300e04c02004048000100300e04d0c0080a0120000000c0384904c02004047000100300e04e3f00801012000514100300e04d44004048000100300e10013008010120000400c0381300801860048002070400c03813008010120000400e04c020050d108048000100300e04c0117cb40120000400c0381307001010e78000dd0406903813008010120000400c5580e04c02004048000000400c04c020c06c011c000400c0381104c1c004048
  | 8, 1, 6 => 0x21f0400c03813008010120000400c0381300ad400404800010031c103813008010120000400c03ad304c020040480008d0400c038020041e0120000400c03813310020c004800000040ec0300e00801011c002341003013008011b0048000100300e4c013008010120000400c03802004040543f8000000400c0441302c01011c000400c60c0e04c02004048000100317803813008010120000400c0441300801010278000100300e04c1c0040a0120000400c0385d04c02078048
  | 8, 1, 7 => 0x100300e04c0b0050d0120000417a0300e06402004048000dd0300e04c020041f0120000400c04c020046c1080480000c03813008012c81f0120009f4100300e04c02004048000290400c0381300801056000374100381104c02004048000101a40c038130081e0120000400c038130080192c048000290400c0381302c010120000400c0380200446b58048000000400c0441302001011c00000100301302c01028047000100300e04c1c0040409e000042d50300e04c02004048
  | 8, 1, 8 => 0x100300e09013008010120000400c1741300801010838000100300e0657e00801012000514100300e04c020c00480001003013009440046c0120000400e04c0200442648048000100300eb6013008010120000400c0393404c02078048000100300e008010c0460120000400c04c020046c07c048000100301104c19008010120000400c0500e04c020c004800010032d703813008010120004e8100301104c020040480008d0400c038a400801012000000100300e0081e118047
  | 8, 1, 9 => 0x1003813008010c042012000000100300e008300103f7000000400c0380200404081c000400c0381900801010838001f30400c03813008010120000400c0381104c020780480001003013008ca0046c0120000400c038130641c004048000000400e04c0207842011c000400c5340e04c02078048000000300e064020041f011c00b64100300e04c020040480001055c0c03813008ac0120000400c038130080164c048000000400e0441900801011c000411d0300e04c02004048
  | 8, 1, 10 => 0xa4100300e04c020c1c000400c038130083017c048000000400c0381300801035c000400c04c020046c6c8048000000400c03802420040fdc000400c04413008010106e8000000e4100300e00801011c000400c0381300843004048000105e80c0441300801012000048100300e008011180480001003013520020046c012000000100300e04d1e008047000100313f03813148010120005b0100305d04c02004048000100300e46813008010120000008d0400c03802004047
  | 8, 1, 11 => 0x390400c03802004040fe0000000c044130080107c047000100305d04c020046c012000048100381300801108048000000400c0381302c1e011c000400c044135f802004048000100301104c4f008010120000417a0300e04c1c0040480008d0400c03802004040fe0000400c038130081e010278000100325203813008010120000400c038130080101064800010534500381300801012000374100300e04c02260048000100300e1bc13008010120005b0100300e06402004048
  | 8, 1, 12 => 0x7d0400c0381900801012000000100304b04c02004047000100300e064020046c0120000400c0381313c1c004048000100300e008010b0460120000a48d0400c03813008018000100500e04c02004040560000400c0393000801010278000100381300801118420120000400c0386804c02004048000100301104c020040420e000000100300e04c8b004047000100300e04c023a030012000000100313f04c02004837000100300e00801108040fe0000400c0381302c010c0048
  | 8, 1, 13 => 0x2db0400c03813008010120000400c0381307001010838000000400e1001300801011c000400c03813b681c004048000290400c038130080110a0000406903013008011b00480023d0400c03813008010120000000c038130700107c047000100300e0080107c040fe000000100300e04d27004047000290300e04c020041f0120000400c03813008017880480001003013008011b1c70120000400c038135ec0b004048000100300e45402004420120000400c038a404c02004048
  | 8, 1, 14 => 0x100313404c020046c0120000400c038139000200404800010031830381900801012000048100300e04c0b004048000100300e04c4d008010120000a4100300e04c020041f80001003813008010b042012000042dc0300e008010103f800010030130080b0040a012000104100300e04c02004048000000400c008011186c011c000400c03813064020780480016c0400c04413008010120000300e04c020050d07c048000100300e00944004040fe0000400c9380e04c02004048
  | 8, 1, 15 => 0x100300e04c010285f0120000400c53413008011b00480001050c0c03813008010120000400c5740e04c02028048000290400c03813008ca0060000400c038135f8010b004800190234100300e008010120000426e0300e04c0200404800010032de0381300801012000000100300e04c020040470001054c0c16413008010120005b0100300e04c1c004048000100300e04c0b004460120000400c038130045f010e7800010032dd03813008300120000a4100300e04c02510018
  | 8, 2, 0 => 0x1003013008010286c012000234100300e008012c804800010b7c0c03813008010120000400c0381300801508048000000401104c1900801011c000417a0300e04c02078048000000400c0389200801011c000400c04c020046c010e780007d0400c04413008010120000400c03813008019c8048000100300e31002004460120000300e04c020041f012708000100301104c020046c012000041570300e04c020c00480000004013008011b042011c00000100300e42802004047
  | 8, 2, 1 => 0x100300e04c02005dc0120000400c03ae204c02004048000100381331002004420120000400cb840e04c02004048000100318304413008010120000411d0300e06402004048000100300e04c4f0081e0120000417a0300e17002004048000100300e45413008010120000400c0500e00801118048000100300e17402004040fe000042e00300e04c02004048000100300e04c1c0046c0120000400e04c0200442848048000100300e00801118043220003748d0400c03802004048
  | 8, 2, 2 => 0x101a40c03802004040fe0000400c7041104c02004048000100300e04c020780420e0000400c03a5704c02004048000290400c0385d04c02006000000100301302c011b0047000000300e04c020781f011c00514100300e00801118048002840400c03813008010120000008d0300e43002004047000100300e04c0200404b8e000000100300e04c024440470001003013008011b00409e0000400c5c013008011b0048000100300e04c0200663012000374100300e04c020040d8
  | 8, 2, 3 => 0xdd0400c12c13008010120000a4101a40c03813008018000100300e00801118d5012000514100381300801108048000000400c6041300801011c000400c0381300ae40040480400c0500e04c020040439e400000100300e04d8b00804700010030360381300801012000040140381300801108048000100300e04c0117ec7012000000105e81104c02004047000100301104d0c008010120000400c9640e04c020040480000c03813008010c01f0120000400c60c0e04c1c004048
  | 8, 2, 4 => 0x100300e04c02004049fe0000400c0442404c02004048001450400c2f813008010120000400c04c19008011b0048000000a4100300e00801119c000400cb980e04c02004048000100300e04c0200404b960000400c038e404c02004048000100300e04cc402c01012000000100300e0080143c0470001051c0c0381302c01012000000100318304c0b0040470001054c0c03802004460120000400c03934008010103f8000100300e04d0c070010120005b0100300e04c02078048
  | 8, 2, 5 => 0x400e4540200442011c000300e04c020044607c048000100300e008010103f39e0000400c03813008bd004048000290400c0381300ae70060000400c0381300801490048000290400c0393404c020060000400c03811008010103f8000000400e00801108040fdc000400c5340e008010103f8000120300e04c020041f0120000400c04c02005f91b0048001450400c038135f801012000640100300e04c02004048000100300e064020041e0120000411d0301104c02004048
  | 8, 2, 6 => 0x10032e80381300801012000374100300e04c02004048000290400c0381104c020060000400c5540e04c02004048000000a4100381300801109c000400c03a6a04c02004048000290400c5340e04c020060000400c038020040a0103f8000100300e008e8004460120000400c038a406402004048000005140c0381351001011c000400c038130081e1b0048000104740c03813070010120000008d0400c044020040470001054c0e04c02004420120000400c0500e04c0b004048
  | 8, 2, 7 => 0x400c0380b004040fdc00000100300e04c021fc047000100300e04cc4004042260000300e04c020042c07c0480008d0400c038020050d01200003198038130080107c048000100300e00801010270fe0000a4100300e04c020040a8000940400c03813008010120000008d0400c0381c004047000100306f04413008010120000417a03013008011b0048000100300e04ea0008010120000a48d0400c03802004048000100313f03802004460120000a4100300e04c02004e78
  | 8, 2, 8 => 0x3013008011b01f011c00000290400c0381302c017000100300e04c02328300120000413f0381300801108048000290400c038130080109e000041530300e04c0b004048000000400c038b700801011c000400c04c4f008011b0048000000400c0381900801011c000400c0385904c02004048000100300e04c02510300120000400c04413008010780480001003813008e8004420120000007e0400c03802004047000100300e04c02ba4300120000400c60c0e04c02078048
  | 8, 2, 9 => 0x104740c038130081e0120000400c1400e04c020040480016c0400c04c020046c012000000100300e04d4c0040470007e0a4100300e04c02006000000104740e06402004047000290400c039f004c02006000bac100300e04c02004048000100300e00801118040560000400c3580e04c02004048000100315504c02004420120000400c04c020046c010838000100301129013008010120000400cba80e04c02004048000100300e04d0c0081e012000000100300e04d5e004047
  | 8, 2, 10 => 0x100300e04c02006a20120000417a0300e008010103f80000c0500e04c020041f012000000000400c04c0b02804600000234100300e0081e011c00000100d80e04c0200404700010a540c03813008010120000400e04c0200442010158000000400c0441300801011c00042770300e04c02004048000100313f0381302c01012000000100300e04c016e0047000290400c0381306402006000000100300e04c1c028047000005b00c1741300801011c000300e04cc40080107c048
  | 8, 2, 11 => 0x100300e04c0b004040560000400c03813008b90040480001055c0c0381302c010120000a4105e80c03813008018000100300e04eee008010120000400c60c0e04c0117c048000100301104c02004040fe000042ed0300e04c02004048000100300e04c02004048f20000400c04c020046c01278800010a600c03813008010120001a40c0f80e04c02004048002ec0400c0381300801012000234100300e008010c0048000000400c0381307001011c000a4100300e04c02004048
  | 8, 2, 12 => 0x100300e04c02004049c20000480c03813008010102780008d0400c038e500801012000000100312a03802004047001530300e04c020041f012000234120400c03802004048000290400c0381313c020060000400c5740e04c1c004048002b00a4100300e04c020060000400c038020040420c3f80029c0400c03813008010120000400c60c13008011b0048000100300e04c1c004040fe0000000c038020041f0103f7002a90400c03813008010120000400c03813008012e8048
  | 8, 2, 13 => 0x100300e04d5e008010120000300e04c020041f26c048000120400c038130080109e0000400c0380200446108048000100300ea8019008010120000400e04c0200442011b780016c0400c03802004040fe000000100300e008010c4047000290400c038130080120e0000400c04d0c008011b0048000060400c0381300801012000374100300e064020040480008d0400c0380200446012000000100300e0092b004047000000a40c038130080107dc000400c038a404c02078048
  | 8, 2, 14 => 0x10bc40c03813008010120000400c038020046c0103f8000101a40e04c02004040560000313f038130080107c048000104740c04c020046c012000000100300e04c0207804700010032f00381300801012000234100300e008010b0048000100300e008011181f0120000400c03aef04c02004048000295b0100300e04c020060002341003813008011080480000c03813008e80041f012000000100300e04c02138047000100300e04c020040428e000000100300e1d402004047
  | 8, 2, 15 => 0x40500381300801011c000300ea7c130080107c0480007d0400c03813288010120000400c038130081e0103f8000290400c03813008011b20000400e04c020044207c048000100300e04c025ec01012000000100300e170020040470000023410030020046c011c000400c5580e008010103f8000103b00c0500e00801012000000100300e4c002004047000dd0400c0441300801012000040820381300801010278000000415504c0200442011c000400c0441370002004048
  | 8, 3, 0 => 0x100300e290130045f012000042f40300e04c02004048000100300e04c0b004420120000400c03813008016200480008d0400c038c4008010120000300e04c020041f010158000000400c0ec1300801011c000400c038e504c02004048000100300e04c02006f3012000000100301106402004047000100381104c02004040560000400c0381300801012f28000120400c038130080101200074c1003813008011080480008d0400c0381302c010120000400c60c0e008010103f8
  | 8, 3, 1 => 0x100319803813008010120000301403813008010102780027d0a4100300e04c020060000400c0f80e04c02004048000000400c03934008010fdc000a4100300e04d0c0080180008d0400c0500e008010120000400c29013008011b0048000100300e04c02005ad0120000400c0381302c0107c048000290400c0381900801012000000100300e04c56004047000100300ebd413008010120000400c0385d008011180480007e0a4100300e008010120000a4100318303813008018
  | 8, 3, 2 => 0x10030d604c020040409e0000400c0393400801118048000290411d0300e04c020060000400c038135f8020c00480008d0400c03802004040ca000000100314d13c0200404700010032f703813008010120000400c0381300801608048001dd0300e04c020041f0120000400e1741300801108048000100300e2cc13008010120000313f0384904c0200404800010bd80c03813008010120000411d0300e008010103f8000101a40c03802004460120000400c0391404c1c004048
  | 8, 3, 3 => 0x100300e04c02006120120000400c0381100801118048000000a48d0400c03802005c000400c03813be402004048000000400e0080111842011c000400c5340e00801118048000000400c5581300801011c002341054c0c03802004048000060400c03819008010120000a4100301104c02004048000dd0400c038130081e0120000414303013008011b0048000101a40e04c0200442012000042f80300e04c02004048000100300e04c022e46c0120000001003013008011b0047
  | 8, 3, 4 => 0x105340e04c0200442012000514100300e04c02028048000000400c038190081e011c00234100301703802004048000104740c1a013008010120002340c038130080107c048000100300e00801028460120000400c03813310020040480001003013008011b0040fe0000400c0381337801010278000100393404c0200442012000042af0300e04c020040480001003013008011b1420120000400c0385d04c0b004048000100300e04c020043a0120000400c0380200446010e78
  | 8, 3, 5 => 0x100300e0080107c9b0120000400e04c020040a1080480000c038130080107ead012000042fa0300e04c0200404800010030140381300801012000234100313f03802004048000101a40c03813008010560000400c0380200446010278001520400c0381300801012000000dd0401104c020040470000c03813008011081f0120000400c038a4008010103f80001003813008011080439e0000400c03819008010c0048000100300e04c02004043220000400e0441300801108048
  | 8, 3, 6 => 0x10032fe03813008010120000400c8cc0e04c02004048000000400c044130081e011c000400c03813bf402004048000000400c03802004040fdc000400c0381300801010328000120400c03819008010120000000004011064020040460001003813008011080409e0000400c0380200446b1804800010bf00c03813008010120000400e04c02006b2108048000100300e45013310010120001f4100300e04c020c0048000290400c038a404c02006000bec100300e04c02004048
  | 8, 3, 7 => 0x400c0383d00801011c003741003013008011b00480000c03813ad4020041f0120000400c038130080176c0480000c03813008019c41f0120000a4100300e04c02078048000000a4100300e04c02005c000400c03813008e8028048000100300e0441302001012000234100300e00801010158000100301104c0200430012000041530300e04c02004048000100300e0080101015082000000100300e45402004047000100300e04c02004d50120000400c03813008e8010e78
  | 8, 3, 8 => 0x104740c0381333401012000048100d80e04c02004048000000400c1a01300801011c0004069030b304c02004048000120400c04413008010120000417a0300e00801118048000100300e04c02078ba0120000a4100300e04c020043f80011c0400c03813008010120000300e174130080107c048000100300e04c02004270560000400c05c0e04c02004048000100300e064020042c012000040820300e04c02004048000100381306402004420120000413f0384004c02004048
  | 8, 3, 9 => 0x400c04c4d00801011c00ae0100300e04c02004048000100300ea7c13008010120000400c0380200446010838000000300e008011181f011c000400c4fc0e24802004048000105e80e04c02004420120000400c04c020046c5bc048000690300e04c020041f012000000100300e04c012d0047000100300e04c0207aff012000000120300e04c02004277000000400c064020046c011c000400c0441300801118048000100313f0381300801012000000450400c03802004047
  | 8, 3, 10 => 0x29e234100300e008010120000400c4fc0e04c020048380001003813008011080420e0000400c038130080101301800000040690381300801055c000300e044130080107c0480016c0400c03802004460120000000e04c020044207c0470000c5340e04c020041f0120000400c0381300801010158000000400c03813008b9011c000400c03813c0002004048000100381313c02004420120000400c0381931002004048000100301104c020042c0120000300e4d0130080107c048
  | 8, 3, 11 => 0xc038130080107c0409e000040ec0300e04c02004048000100300e008011186c012000234100300e0080107c048000100300e04c0200404c0a0000a4dd0400c03813008018000120400c03875008010120005b0100381300801108048000100301104c020043a0120000400c0380200446b44048000290400c04c020046c0120000001003013008015080470008d0400c03802004420120000400c0384b04c02004048000dd0400c03802004040fe0000400c0500e06402004048
  | 8, 3, 12 => 0x100381104c19008010120000400c0501104c02004048000000a4100300e06402005c000400e04c020046c108048000000303e0381300801011c00041530300e06402004048000001f8290400c03802005c000400c038130081e118048002a90400c04c020046c012000c10100300e04c02004048000120400c038130081e012000374100300e0f402004048000100300ec0c13008010120000400c038130081c078048000100301104cc400801012000041dd0300e04c02004048
  | 8, 3, 13 => 0x400c5541300801011c000400e04d0c00801108048000100300e04c02004420120000e4100300e04c020040480000c0385d04c020040409e0000400c4fc0e064020040480029e0400c0381300801012000234100300e17402004048000120400c0ec13008010120000001003011008010103f70008d0400c0381300801012000000100300e04c1e17c0470000c03813064020041f0120000400c6ec0e04c0200404800000040820381300801011c000400c0381300801011b78
  | 8, 3, 14 => 0x104740e04c0200442012000042dc0300e04c020040480000c0381313c020041f01200074c100300e04c0200404800000018100300e00801011c00374100500e04c020040480008d040690300e008010120000400c038130080107c0480017a0300e04c020041f0120000400c0381300801ab40480001003013008010c06c0120000417a0381104c02004048000000a4100301104c02005c000411d0300e0080111804800010c140c03813008010120000a4100300e008010103f8
  | 8, 3, 15 => 0x8d0400e008011080470008d0400c5340e008010120000300e04c020041f010838000100313f04413008010120000481003013008011b0048000100314d4fc13008010120000000c038020041f26c047000100300e0640200404056000234100300e4d002004048
  | 9, 0, 0 => 0xc038130080107c0470400c038135f8020040480400c0381313c020040480417a0300e04c020040480400c0381306402004048000100300e04c0b0040470400c03813008010102780400c03813008010280480400c0381300801010e780400c0381104c020040480001003813008011080470400c5340e04c020040480400c0393404c02004048000100300e00801118047040690300e04c020040480400c0385d04c02004048
  | 9, 0, 1 => 0x100301104c02004047000100300e06402004047374100300e04c020040480400c03813008012c80480400c03813008010103f8000100300e04c020040470400c038a404c020040480400c03813008010780480008d0400c038020040470411d0300e04c020040480400c03813430020040480400c60c0e04c020040481f4100300e04c020040480400c03813008011b00485b0100300e04c020040480400c0381300801010838
  | 9, 0, 2 => 0x400c03813008010101580400c4fc0e04c02004048000290400c03813008017041530300e04c02004048000100300e008010103f70400c0500e04c020040480400c03813310020040480001003013008011b00470400c03813008010b00480400c0381300801118048048100300e04c020040480400c03813008010c0048000100300e04c020780470400c0381300801434048000100300e04c1c0040470a4100300e04c02004048
  | 9, 0, 3 => 0x400c038130080107c0480400c0381300801108048234100300e04c02004048
  | 10, 0, 0 => 0x100300e04c02004047
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 54
  | 5 => 64
  | 6 => 74
  | 7 => 84
  | 8 => 94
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
  | 0, 0 => 0x1c0000000000000000000cda000000000007fffffffffffc3f8000000000fc0000000000007fffffffffe00000000000000ff000000003f0000000000001c1f0f0e78601e3c78f199e3b0739999acca03366cd9aab36d0000000000000000000000000
  | 0, 1 => 0x3ffffc000000001fe00fff8007e0007ffe01ffc3fffe000000000000000000007fffc000001ffffe000007fffe000787000000003c7800f1c03800ccd0000000066cc019b400000000000ffffffffffc00070000000000000000000078e0
  | 0, 2 => 0x3ffffc00000fe1e00000000007e0000000000003fffe0000000000000000000000000000001ffffe00000000000007f83fc38fe03f80f0fe1fffffffffffffffffffffe0003fc00000000fc000000003ff800000000001ffffffffff8000
  | 0, 3 => 0xffffffffffc0000000000ffffc63333299afe64c9932aa64947381818c0803060c1822336c707c0000000078f00000078ece0007870003f0003fff000001c1f0f0e7867fffffffffe00000000000000e3f80000003f878e733335994000000000066d0
  | 0, 4 => 0x7ffff80000000000000000000fffff00000000000000000001f80000000000001c0000000000000000000cda00000c0c000000007efc0183038fffffffffffffffffffcc978000000000000000000000000
  | 0, 5 => 0xffffffffffc0000000000fffe0000ff07f87ffff8000000003f00000000000000000003f7800703031810060c18304460c8e0007ff3fc000003c7800f1c03800ffd7f80000066cc019b400000000000ffffffffffffffffffc000001f8000000000000
  | 0, 6 => 0x1ce60000003ffffc000000001ffff0000007ffff80000000038001e0000000000f00003c700e003300000000019800066d0ffff8000003ffffffffff00000000ff07f8000000000000003ffffffffff1c07ffffffc0780e730000000066cc0000066da
  | 0, 7 => 0x7f83fc00000000000000000000000007ffff80000000000000000000e3f80fe03c3f8780000000001c7f00000000000ff007ffc003f0003fff00000001ffffffff81ffffffffe003c0001fe0ff0ffffffffffc0000e003ff4000000019b30066d0
  | 0, 8 => 0xe3ff9997fffffffcc99ff325fffff00f8078e03f80fe1e03c3fffe01f00fffffffffffc07870003c3800000001e3c0000001ce67fffffc0cd9bfffffcdb40000ffffff800007ffffe0003ffffffffffffffffffffffffffffc000001f8000000007ff0
  | 0, 9 => 0x7f8000380003f8000fe01c633fffffffe64cfffffe6497f001f9e00000000fdf803f787fffc000001fe6cc000007ffaff000000003f0003fff00ffe00000ff07f87ffc07fffe1fc3c0000000000fc000fffc0000000000000001c0000000007f00
  | 0, 10 => 0x38fe03f80f00001c1f0f0e78601e3c78f19800038001e1c00000000fdf803f7800000000001c7f00000007f0f000000000038ffe3c78ccfe1fc1f0f0e7860000078f001e383801fe1c0f300387f1e0cfc71ff800000001fff00000007fff
  | 0, 11 => 0x1f07878c3cff0e1c387330e263800c0c0000000060c0019b400000000000fc000fffc0000000003fc0001c7f01fc0007f0f1ce666680000cd9b36600cdb5ffffff07f8000000000000003fc0199a000fc000cd9803ff800003301981c7f01980507f0f
  | 0, 12 => 0xffffffffffc00003ffffffffe3fff0f1ffffffff870ffe1c7f8001fff00000000fffc03c707f803ffe00000000000000000e0e078730200c183c7888f1d00000ff07f87e0007ffe01fc03fc00000000fc000000003ff870003c39e0000001e3c0078e0
  | 0, 13 => 0xffffffffffff000000000ffe1fe00000000000000000000000700199acca00000cd9aab368007fc001ffe07ffe0007f800f1c00666b3000000336600cda1c000f0e78001e0078f181e3b3fffffffffffffff000003fffff803fc0001f8001fc0007ff0
  | 0, 14 => 0xe00000000000f1e3c78ccf1c1c1f0f0e7860000078f001e3b00001fe0ff0e3f80fe03c00007fffc00000007efc000007efee000787000000003f7e00f1c00000000000000000000000000739999a00000000cd98033680e000000001f80000000066d0
  | 0, 15 => 0x1ce6666b3280000336600cda00000ff07f87fffffffffffffc739999accafffffffffff36d0e003334000000019b30066d0e0007803c000f003c00c0f1d83e3f0f19fbfe7cf870eee1c5c70000000000000000000336800003fffffe07ffffffff800f
  | 1, 0 => 0xfffffffc0000000000000000000000000007ffc0000001fc3ffc00000000fc000000003ff8007fc001ffff8001fff80000fff007ffc00000000000000001ffff0000007ffff800001ffff800000000000000cd9803c70007fffffffe07ffffffff800f
  | 1, 1 => 0x38fe0000000fe1e39ccccd6650000066cc019b680001fe0ff0ffffffffffff87f0003f3800000001fbf007ee0e0f860630200f1e306088f1d839c0ccd6040183066cd119b6383e1e1cf0c0000000000000000003301981fffff9b3557f0f
  | 1, 2 => 0xe0007fffffc00003ffffff1c1c000f0e0000000078f001e3800381818c0803f7efdfbbb06400703031811ffffffffffe0c8ffffffffffc0fffc000fffffe0000ff07f8700007f0001fc000000000000fffff000003ffff07c0000000078f1e3c6678ec
  | 1, 3 => 0xe00078700000000000000f1c1c1f0f0078001e3c78f199e3b38c67985cc51f319cc66973157f800000001f8000000007ff000007f83fc00000000000fe1e3fff0000007ffff8000001c7f8001e1cf0c00000f1e333c700e730000000066cd9b35566da
  | 1, 4 => 0xe0f87873c300f1e3c78ccf01800000000007f9b37fff540000700199a00000000cd98033680e733ff5ff5c7fcdff37d7fdfff007ffffc00000000000000001c0c0c60401e3c78f19983200001fe0ff0fc000fffc000000000000000007efdfbf770000
  | 1, 5 => 0x38fe03c00c0fe1e0000f0000071fc0780001fc3c0000000000e3fe6000003f878e733031810066cd8304466daff000000003f000000000fffffe00ff00007e0007ffe01ffc0739800000003f7e00000336d7fffc00000000001fffff8000
  | 1, 6 => 0x7803c038fe03c00c0fe1e3800ccd0000000066cc019b4383e000000000000000003c700f83c000001f870e000000713ff007ffc003f000000000ffe00000000000019b366cd5400000000000000ffffffffffffff8e000000000000019b30066d0
  | 1, 7 => 0xffff807c03f8fe03f80f001e1c000f0e0007e0007ffe01e380000000000003c78f1e33000070003ff800000001e3c0078e0ffffffffffc00000000000001c6003328007e000193200648073ff99afff03fffcd9bff36f80703031810060c1e3c4460c8
  | 1, 8 => 0x1c0000000000cc0000000cdb40000ff07f80000066000198000001818000fc000fffc030607e7f3f3df9c07efdfbf777efeffffffffffc701fc07f0f01e1c000f0e00001e3c78f199e3807001fff00000000fffc03368007fc001ffff8001fff807ff0
  | 1, 9 => 0xff000000003f000000000ffe1ffff0000007ffff800001fc3f83e1e00f0003c78f00303c7600003fc0001c7f01fc0787f0fe0f800000038ffe000000ffde0000f0078001e00780181e0300001ffffffffffffffffffffffffc03e01e00000000000000
  | 1, 10 => 0x1ce6666b32800003366000001fe00fff8007e0007ffe01ffc3fffe0000001c07f000000078007fc03fffe07ffe03fff800ffff80000003ff1e000000fff8000000000000000000001fc3f8c66665335fffff3267fcc97ffffc03e01fffffffffffffff
  | 1, 11 => 0xe3199994cd40cd9b366aa324bc1f0f0e78601e3c78f199e3b3fffe000000ffffffffffffffff800000001f8000000007ff01c007fffffc00003fffffcda1ffffffffffffffffffffe000003fffe000fe007ffe003ff80707c0000000078f00000078ec
  | 1, 12 => 0x1ce6666b32800000000000001fe000000007ffff800001fffc0001fe0000fc000fffc03f800e003334001f8001fff8066d0e0f87873c300fdfbf7eeef1d9c00000000000000000001e3838ffe665ffffffff0207fcc978e7fffffffe07ffffffffe6df
  | 1, 13 => 0x1ffccccd6657f9b366cd55ffebffffffffff00000fffffc07800003fc1fe1ffffffc0787f0f000000000038fe03f80f0fe1fffff000000000007ffffffffc7399980cc003366cc028336d7fffffffffe066cd9b35566da
  | 1, 14 => 0x7f80003ffffffff00fe1fc000f0e00001e0078f001e3b07c00000000fc0000000003880e003334000000000000066d0ffff8000003f000000000fffe39cc000000019b30000019b68739800000003366000000000707c03c61e6078f01c399f8ec
  | 1, 15 => 0xffffffffc001fffffff00000000000000019800000019828700199a000fc0000000000000e700000000060c00000066d8ffffffffffc000000000001e00000ff00007fffffffffffc3c0ffe061ffffffff0207fc087f07c3c39e18078f00000078ec
  | 2, 0 => 0x7c03f8fe0007f0ffe1e39ff00000001fff8000019b7c000000000003f7efdfbb800000003ffffffffffe000000000e000000000000003c7800f1c039ccccd6657e64c9932aa649783e0000000fffff000003ff780003c01e00078f1e3c66780c
  | 2, 1 => 0xffff807c03c000000000001e039cc00000071ff3000001ff7c0001980cc003300cc028330500000000001c7f01fc0780000000060600000000336600c1800000ff07f871fc0000001fc3c0000000000fff80fffc03f878e733ff5ff4066cd9b35566da
  | 2, 2 => 0x38fe03f8000fe1fc000f0e000000007efc01e3800001ffffffe3f80fffffff87f07c3ff9ff9c7ff1ffc7e7fef1c007e6bc000f003f66c0fdb80000ff07f801e3c78f199e0300381818c0803366cd9aab06400703c31e10078c1e306478cc
  | 2, 3 => 0x7f800038fe0000000fe1e39ccccd66501fbf7efddd9b6bfffffe0ff0ffffffe03c3fff80003ffffffffffffffffffff000000000038fe0000000fe1ffffffffffffe0007ffe0000038ffe000000fffff000000c97ffffc000001ffffe000000000
  | 2, 4 => 0xe0f878700000f1e3c7800f1d807c3c3ce1cff870e1c33387240001ffffff00000fffffffffffffffffffe00001fffffffffff007ffffc000000000000001ffff00ffff8e03f80fffe03c3fc01fff00003fff0003fc00780003fc0001c0001fc0007f00
  | 2, 5 => 0xe0f87ff3ff0000000000000003800ccd0000000066cc00000003fffff00003ffffffc0000780003fc00000000000000000000007f83fc00f003c00c0f0180000ff07f87ffc07fffe1fc3f83e1e1cf0c03060f1e223c7400703ff1ff1c7fc1ff07c7fcf
  | 2, 6 => 0xff007ffc0000fffc000ffffe1fe000007fffe0000001ffffc0000000000000000000003ffffffffffffffc7f01fc0787f0fff007ffc00000003f7e00fde00000ff07f87ffffff01e1fc3c0001fe0ff01c07f01fc3c07800003fc1fe1c7f01fc0787f0f
  | 2, 7 => 0xffffffffffff0003fff00ffe00000ff07f87ffc07fffe1fffff399f9ecca03366fdfaabf7d00003fc1fe1ffffe000007f0ffcfe00000000fdf800000fdfdfe000000007ffffffffffffc00001fffffffffff000003fffff803ffe001f8001fff807f00
  | 2, 8 => 0xfffff870003fffffc7800ffffffff00f8078003300cc14034383e1e1cf0cfffffffffffc7600000000000078f1e3c660000ffff8003fffffffc000fffffe01ff00000001fff800000003c739999acca03366cd9aab36d00003fc1fe1c7ff1ffc7e7f0f
  | 2, 9 => 0x3ffffffffff00003800ccd000019b366cd559b43fc01fffff0fff80ffffc3ffff07c3fffffe078f1ffffff8ece0ff80000000fffc00000f1de39ccc0c000019b360c0019b687c1e063033fc087021c4c088f07ffc39ffe07fffe3c7ff8ef
  | 2, 10 => 0xfffff873c33fffffc78ccfffffe00fffff87e0007ffe01ffc3fc01fffffffc000ffffffff80e733335994066cc0000066daffffe66b32bfffff366aaffffffff0000007ffffffffffffff83e1ffff0c03c78ffff33c760e733335994066cd9b3550000
  | 2, 11 => 0x1ce60000003ffffc00000ffbfc1f0ffe7fe01e3c78f199e3b3ff99fffccaff366fffeabffd71800cca661f990064ca81925e0f87873c300f1e3c78ccffffc1fff0e78601ffff8f199e3bf83e000000003c78000003c760f83c000001f870e1c3998713
  | 2, 12 => 0xe0f87873c33ff1e3fffccf1d9c1f000000001e3c000001e3b3fc01e1c000fc000000003ff87e003c3800000001e3c007ef000007ffffc38fe03ffff0fe1fc1f0fce7e601fbc7ef1d9fbbb8001e1c000fc000fffc03ff800003fcbfebc7f01fccfaff0f
  | 2, 13 => 0x3fc00fe00000f0001fffff00f807ffffffffffffffc7c1ffffffffc387fffffc389ff803ffe001fffffffffffff000007f83fc38000000000fe000000fffffff1fc07f01e1fc3fffffffffff0000000000000000003ffffffffffffffffff0f
  | 2, 14 => 0xff007ffc03ff0003fff0fffe1ffff00f807800000000000003fc01fffffffc000fffc03ff800003c39e1800001e3c66000000ff8003ffc0fffffffff001fffff00f8078e03f80fe1e00000001fe0ff0fff99fe67d7f87807fffc1fffc7ffffc07fff0f
  | 2, 15 => 0x1cffe66bffc0cd9b366aacdb5ffffffffff81e3c78f199e3b0700199acc003300cd9a8336d707c0001e18078f00006678ecffffffffffc00003c7800f1c1fffffff8007fffffffe01fffc0001fe0ff0fffffff9bebf87fffffffffffffffe000000000
  | 3, 0 => 0x3ffffffff0000000000ff07f87ffc3ff0fe7fc3c038000000003c78f1e3330640e733ff5ff400000000000000fff87fffc33ff1e3fffccfff9c6330000007e64c8000006497fc01e1c000fc000f1e003ff8707c3fc1fe0078f00000078ec
  | 3, 1 => 0x66033000cd9b366aacc140000ff07f871ff37fcdf5fc3c7399ffaffa03366cd9aab36d7fffc03e01e000000000000001ce67e6bf280fd9bf66eafdbdfe00fff8007e00078f001ffc00001fe0ff0ffffffe03c3fff8000000000007ffe0007f800f
  | 3, 2 => 0xe3199810c13f3264c1844324bfe0ffff879fe0007ffe01ffc00000000000e3f80fe03c3f87ffffc000000000000000000f0e3198014014700640190500400000ff07f8000007f01e000007c1e003003fc3870e1ccc3898e733ff5ff5ffffffffffffdf
  | 3, 3 => 0x1f0787803c3f0e1c380300e260000ff07f871ffc7ff1f9fc3c0001fe0ff003300cc0283f878e733335995ffffe0000000001c0066680000cd9b366aacdb5ffff00f8078e003800e0603c0700199a000fc000fffc03ff87fffffffffff8001fff807fff
  | 3, 4 => 0x1ce066680000c18336600cdb1ffff00f8078e03f80000003c0739999accaffffffffffffff80000000000066cd9b35566dae0007e7000000003f7800fdc1ffff0000007ffc0000001ffff8fe7e7df3d03c78f1e333cf680000001fe1c7f00000787f0f
  | 3, 5 => 0xffff8000003ffffc0000001e1fe00ffff867e0007fff99ffc00c06061031fc081020444080f0003c38000066cdfbf5578e000ffffffffc0fffc000ff001e0000ff07f801980660141982bffff99a000fffffcd9803ffffe003ffc001c0001fff007ff0
  | 3, 6 => 0x7fffffc000000000000000000ff07f871ff37fcdf5ff7f83e1e1cf0c00000000003c700e7ff33599407fff9b35566dffcf87e7bc300f1e3f7eccfdf801cc000665019b3000154002bfffe000000fffff000003fff80003fc1fe0066cd9b3550000
  | 3, 7 => 0xe3199994cd7f0000c990032400000ff07f87fffc7ffff9fc3c739999acca03fffcd9bff36d71800cca001f993264caa9920ff007ffc003ffe03fff00fffe000000000071ffc000001fc3c0000665335000003265540000f8003c6001f80001c3800710
  | 3, 8 => 0xfffc000ff0001fe000000007e00066cc01ffc0000000000003366cd9aa80007f803ffffe1f8001fff807ff01ce600000000000000000cda1c1f000000001fbf000001e3b3fc01fe0ff0fff80fe03c3fff80000000001c0000000007f00
  | 3, 9 => 0xffff8000000701fc07f0f01e1ffff00f807ffffffffffe0003fffe01c00c1c07f01e030078007fc001fe007ffe00078000fe3ff9997ffc0fffc000ff325ffe00ffd0007e0007fcc01ffc383e1e1cf0c03c78ffffffc7670003f3998006601fbc507eea
  | 3, 10 => 0xffff807c03c701fc07f0f01e1fe00fff8007e000000001ffc38001ffc000fc000fffc03ff0707c3f3df9c078f1fbf7778ec00007ffffffffffffffff0001ffffffffff80000000001fffffc01fffffffc000fffc03ff800003030000078f1e3c6660c0
  | 3, 11 => 0xffff8000003ffffc00000cdb5c1f0f0ff8781e3c78ff9fe3b3fffffffffffffff000003fffffffc00000000000000007fffffffffffffc0fffc000fffffe39ccccd66501fffe6cdff9b7c7f9f9fbcfb03366cd9aab36d707c3c39e18078f1e3c6678ec
  | 3, 12 => 0xe0f87ff3ff00f1e3c78ccffde0000ffffff800007ffffe000383e1980cc003f78cc0283f7700003fffffe00001fffff8000ff007ffc003f0003fff00ffe00000000000000007ffffe000383ffe1cfff03c78f1e333c7780000000001f993264caa9925
  | 3, 13 => 0x7febfeb8fe03fe6fafe1ffe00fffff87e0007ffe01fffc03fffe0fff03fff0003fc007807fc001ffe07ffe0007f800f00007803c03fffffc78ccfe1e38000000007e0007ffe019b4383e1ffffff03c78f1e333c76718cccca66bf993264caa9925
  | 3, 14 => 0x1f07878c003f0e1c387000e2639ccccd66501fbf7efdddfbfbfffe01f00f0000001fc3c0787fffc000001ffffe000007fffffffffffffffffffffffffe1fc1f0f0e78601e3c7fffffe3b3fffe00000003c78000003c7600000000001f8001fff807ff0
  | 3, 15 => 0xe0007ff000380003ff800ffc0000000000071ff366cd55fc3f83e1ffcffc03c78ffe3f3c76718cffcbfebf993264caa99251cff8003ffc0fffc000ffcdbe39ccccd66571ff366cd55ff7fffffffffff03fff0003fc007fffc0000001ffff0000007fff
  | 4, 0 => 0xff007ffffc3ffffffffffffffffff00f80780000000001fffffc01fe0ff0fc000000003ff800003fc1fe1c7ffdfff7f7f0ffff87873c33ff1e3c78ccfff80000ff07f87fffffffffffffc03fe00000f03fff0003fc00780003301981ffffffffffff0f
  | 4, 1 => 0x7f83fc3fffffffffffe1e3e00fff8007e0007ffe001c400000000000ff366fffea800000000000001ff8f1fffe6000000007f83fc380003f8000fe1e0000ff07f80198000000198287001980cc003300cc028336d00003fffffe00001fffff8000
  | 4, 2 => 0xffffff80003ffffff8000ffffffff0000007ffff800001ffc3fc01fff335fc000fffd57ff87f803ffe000000019b30066d01cfe666bf380fdfb366eecdbc0000fff800000007ffe00000383e1e1cf0c03c78000003c767f80fffe063f8103fff88fff1
  | 4, 3 => 0x1c006668003ffffffffffcda1ffff00f8000e03f80fe0003c3fffe01f00f1c00001fc00078007fc00199407ffe00055000f00007fffffc00003fff000001c1f0f0e7ff81e3c78f1ffe3b00001fe0ff0e3f80fe03c3f878000000000000000000007fff
  | 4, 4 => 0x1f07878c3cff0e1c000000e2601c0c0c604019b366cd559b680001fe0ff0fffffffffff30500000000001fffff9b355000000ff8003ffc0fffc000ffffffc1f0f0e7fe01ffc78f1f9e3bc000001f00f0000001fc3c0007f803ffffe1f8001ffff87ff0
  | 4, 5 => 0xff007f80003f000000000ffe1fe00fcf0007e0007efc01ffc3fc00000000fffff000003ff8707c3f39f9807efdfbf777eee00007ffffc000003ffff00001ffff0000007ffff8001fffffc0001fe0ff0fff80fe03c3f87f18cccca66bf8102040889925
  | 4, 6 => 0x1f06078c30bf0c18387220e2401f000078601e3c0001980033f00199a00000000cd9803f78007c0001e1807ffe0007f800c00000000003ffffc00000ffffffff0000007fffffffe01fffc03fe000fff03fff0003fc00780003fc1fe1c7ffffc07fff0f
  | 4, 7 => 0xffff80000038fe0000000fe1e0000ff07fff1fc07f01fffc3c03fe000fffffffffffffffff8e733ff5ff400000000000000e0f87873c3000000000000001ffffccd665000000000000003fc01fff000fc0000000000007f8cfffe66bf8001fff807ff5
  | 4, 8 => 0x7f83fc38fe0000000fe1fc7f3f3ef9e81e3c78f199e3b00001fe0ff0fff87fe1fcff8fffffc000001ffffe0007ffffffc007e78003f0003fff00fde039ffccd667819bfe6cd5f9b680001fe0ff0e3ffffe03fff8780000000001c7f01fc0780000
  | 4, 9 => 0x7f83fc000000000000001fffffff8007e0007ffe01ffc383e1e00f0003c78000003c767f803ffe001f8001ffffffff000007fffffc000000000000003800ccd660019b366cd559b680001fe0ff0000000000000007f8cfffe66bf8001fff807ff0
  | 4, 10 => 0x38ff9bfe6fa0001fe00f000007e000780001ffc3fffe000000fffff000003ffff0003c38001fffffffffff8e000007ffffff8fe03f80f0fe1fc1f00000007ffff800001e3b0739999acca03f7efdfbbb36d7fffc000001ffffe000007fff
  | 4, 11 => 0xffffffffffc0cd9b366aafffe39ccccd665000000000019b680381e18f0803c78f1e333c6600003fffffe00000000000000e0000000003f000000000f1c00000ff07f87ffffffffe1fc3c0000000000fff80ffffc00007f800000001f8001fff807ff0
  | 4, 12 => 0xe0000000003f0003fff00f1c000000000007ffffff01e000000001fe0ff00000000000000000003300001c7f01980007f0f000780003cc00e1c000330007fe00fff8007e0007ffe01e383fffe000000000000000000007fffffffffe00000000007ff0
  | 4, 13 => 0x1ce6666b3280cd9bfffffcdb5ffff0000007ffffff01e1fffc0001fe0ff0e3f80fffffff87ffffc00001fffffe00007ffffffffffffffc0fdfbf7eeefdfdc000ffe7f871fc07ff1e1ffbffc00000000fc000fffc000007fffc03e01e000fe0000780f0
  | 4, 14 => 0x3ffffff80f00001c63333299a800000000006494700199a000fc000cd9803368707c3cfbe7a078f1e7ceef8ece0f87ff3ff00f1e3c78ccf1d800000007ff800000001fe0003ffffffffff00000000003fffffffffffffe00000000000000
  | 4, 15 => 0xfffffffc00000000000000001fe00c0c0007e00060c001ffc3fc01fff000ffffffffffffffff803ffe001f8001ffffffff000000000003ffffffffff001ffe00fff8007e0007f0001ffc0739800000003f7ef1e33336d007fc001ffe00000000000000
  | 5, 0 => 0x1ce6666b3280cd9b366aacdb5c1f000000001fbc000001fbb8700000000003366cd9aab3687f803ffe001ffffffffff800000ff800003c001fc0000f0001fe00fff8007e0007ffe01fffff3f8000000e3ffe000003fff80003fc1fe000000000007f0f
  | 5, 1 => 0xff006668003f0003fff00ffe00000ff07f871fc07f01e1fffc73980000000336600000336d718cccca66bf993264caa8000fffffffffffff1e3fffccfff80000ff07f87fffffffffffc000000000000fff80ffffc00000e733fffffe066cd9b35566da
  | 5, 2 => 0xe0f800000000f1e3c78ccf1d80000ff07f801fc00001e0003ffffe000000fffffcd9aabffff00c0c08609f993264caa982400ff8003ffc0fffc00000001e39cfccd67d819f3e6cd779b6c0001fe0ff0e3f80fe03c3f87fff33fff995f8001fff807ff0
  | 5, 3 => 0xfffffffffff8fe03f80f0ffffffffff07f87fffffffffffffc0001fe0ff0e3f80fffffff87fffffffe001ffffffffffffffff007ffc003f0003fff00ffe001ff00000001fff8001fe003c00000000001c07f01fc3c0787ffffffe001ffffe000007fff
  | 5, 4 => 0xff878fffc0fffc387ff001e0000ffffff800007ffffe000003fe000fff03fff0003fc00000003fc1fe000001fc07800000000000000000003fffff000001ff0007ff80000000000003c03f8000fce03f7e0003b80077ffffffffffc7f00000007f0f
  | 5, 5 => 0x3ffffffffff00000000ff07f8000000000000003fc01fff00000000000003ff800003ffffffffffffffffffff00000000003fffffffffffffffe00fff8007e0007ffe01ffc003fe000fffffffffffffc007ff800000001f8001fc0007ff0
  | 5, 6 => 0x1ce6666b3280000000000000000000f187980000070e660003ffffffffff03c78f1e333fff8e733335995c7fcdff37d66da00007f83fc3fffffffffffe1fffffffffff800007ffffe0003fffe000000ffffffffffc07800000000001ffffffffffffff
  | 5, 7 => 0xfcfe7e7bf3bfffffffffffdfc0000ccd6650000066cd540003ffffffffff03c78f1e3300007e7f3c39e1807efde3c667efe1ce67f83fc38ff9bf80f0ffbffff0fffffe7fffc7ffff9ffff83e1ffcf0ce3c78ffe333ff6707c0000001fffffffffff8ec
  | 5, 8 => 0x3f0e1c38733000000000000000e03f80fe1e00038c66665335000000000000007f803ffe001ff8f1fffe67ff0fff87fffc3000000000000001ffffffff867ffffffff99ffff83e1ffcffce3f80fe03c3f87f07c3c39e19ffffffffffffff
  | 5, 9 => 0xfffff873c3000000000000001c1f0ff07f871ffc7f01e1ffbfff98000000ff366000003ffd700c0c086080183060c221824ffffffffffffffff366aaffffc1f0f0e7867fffff8f199e3b3ffffe1cf0c03c78f1e333c767fffffffffe07801e0060780c
  | 5, 10 => 0xff007fffc03ff003fffc0fff9c1f000e0060003c00f0180383ffffe1cf0cfffff000003ffffe7f3f3df9c066cd9b35566dafffffffffff8ff9bfe6faffbffff0ffff867fffffffffffff3fc0001f0001c00001fc000787fff3ffff9dffefdffff77ffe
  | 5, 11 => 0x3fffff366aa0001ffc0fffe047f8307fff11ffe3ff99fff000ff366fffc03ffd7fffffc1fe1ffffe000007fffffffe66b32bfffffffffffffff9fcccd66501fbf66cd55fbfbfffffffffffffffffffffff87e7f3ffdffdc7ffdfff7f7fff
  | 5, 12 => 0xf1e3c78ccf1d9ffffffffffff9b37fff55ffe87c1e1e30f3000000000000007fffffffffe078f00000078ecfcfe7e7bf3800000000000001c1f0f0e78671ffc78f199ffbc739999accaff366fffeab36d7ffffff9ff9fffffffc7e7fff
  | 5, 13 => 0x1c007fe800380003fe600ffa1fff0ffff8601e3c78f199e3b3ffffe00f00ffffff00303fff80003fc0001ffffffffffff00fffffffffffffffffffffcdb5fff0ffff867e0007ffe01ffc3ffffffffff0336600000336d00000000001ff8f1fffe60000
  | 5, 14 => 0xff007ffc003ffe03ffff0ffe1fe00fff8007fffffffe01ffc3fc01fffff0e3f80fe03c3f87fffff031811fffff830447fffffffffffffc0c18306088c1900000000000000000000000003fffffffff0fffffffffc3ffffffc3ffe001ff8f1fff807ffc
  | 5, 15 => 0x1980cc383200c8050320bfffffffffffffc07fffe1ffffffffffffffe3f80fe03c000000000000001ffffffff800000ffffffffffffffffffffffffffffffcf7e77fffffefdddfffffc01fff000e0000fe0003f807ffffffffffffffffc0787fff
  | 6, 0 => 0x3ffffffffffffffffffc03fff80003301981ffffffffffe60affffff83fc38fe03f80f0fe1fffffff07f80000000000000000000000000000000000000007ffffffffffc0001fc0007f00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3c4022200009448912200cda1b77fffbfffffffffffffffdffd900a08000fd52a54a803d787ffffffffff255ab56affd58fff402aa0003f54a952a00ffe1c9f0f0e78625e3c78f199e3b0f39999acca27366cd9aab36d6ddfffeffff255ab56affd50f
  | 0, 1 => 0xdbbfff83fc3ffffffaaf0fefffe80fff8007ea957ffe01ffc3ffffffffff92ad5ab57feac7ffffd550aa1ffffea95007fffe4407870001250a3c7800f1c07880ccd0001289166cc019b436effff7fffffffffffffffbff220141000092850a140078e0
  | 0, 2 => 0xdbbfaa81543ffffd52a00feff252aaabd57ffffffffffea9c3fffeaa855092ad5000002ac7c94a8000001ffffea95002a70492aff83fc38fe03f80f0fe1fffffffffffffffffffffffffffd00aa8000fd52a54a803ff8494aaaaf55fffffffffffaa70
  | 0, 3 => 0x6d6aaaa15400000000000ab1f863333299aec64c9932aa6494f381898c0827162c58a2336c727c1410a00978f0a140078ecf6407d7c003f54abfff00f5e1edfafaffd7fffffffffffebf124aaaa0550e3f80540003f879e7333359944e6cd9b35566da
  | 0, 4 => 0x9295555eabe4ab56ad5ff0001b77fffbfffffffffffffffdff6efeaa0550fffff54a803fbfc9000000001faa54a95002a70bc402220001b54a952a00dde16880e8f00036a957efc01abc30eff777fffdaeddbb77fcc97a4955540aa10550000000550f
  | 0, 5 => 0x2440002000000000000000101b77fff07f87ffffff55e1fdfff100a880006d52a54a803f7812703031810060c18304460c8ed6afff3fc32faa3ef8f0fbdefad5ffd7f853dd177cde1df7c00000000006d52a54a8015387fffd550aa1ffffea95007fff
  | 0, 6 => 0xbef72221103ffffd52a00ddf5ffff5542a87ffffaa5401ffff9101e0800049428f0a003c701e2033100004a2459910066d0fffffffffffffffffffffffffb77fffbfffc956ad5abff543edb5555faaf1c07fabfffc0781e7311108804e6cc8910066da
  | 0, 7 => 0x492aff83fc20aa02a80f0aa1f252aaabd57ffffffffffea9c124abfe0ff0e3f80fe03c3f87a4955540aa1c7f00a80007f0fff407ffc003f54abfff00ffe0017faabfff8156ad5abfe003f6effff7fffffffffffffffbfbea03ff40014a245df30077d0
  | 0, 8 => 0xc3bf9997fff6bb74c99ff325f6daa00f8078e03f80fe1e03c2db5555faafffffffffffd57872203c3800092851e3c0078e03ce6777fbbc9cd9bbf7ffcdb40000aabd578000055abfe0001b5aaaa85506d52a54a803fffffffd550aa1ffffea95007fff
  | 0, 9 => 0x49007f8000385403f8000fe018633bbbddfec64cddbbfe6497f101f9e0006d52afdf803f787fffd550aa1ffffea95007fffff407ffc003f54abfff00ffe1b77fffbfffffffffffffffdfe4a55557aafffffffffffd53824955540aa1c7f00a80007f0f
  | 0, 10 => 0x492aff83fc38fe03f80f0fe1fc9f0f0e78625e3c78f199e3b39101e1c0006d52af5e803d786ddfd540aa1e7faaa80007f0fc9bafad3d73affe3d78ccfedfc9f0f0e78625e3c78f199e3b3911fe1c0f3496adf1e0cfc71ffb55550aa1fff54a95007fff
  | 0, 11 => 0x1b07878c3ced0e1c387330e267880c4c0001289162c4019b424801557000fd52afffc0153824957fc0aa1c7f01fc0007f0f3ce666691009cd9b36600cdb5ffffffffffc956ad5abff563ffd01bba000fd52addb803ff824957741ba1c7f01b80507f0f
  | 0, 12 => 0x6d6aaaa15400000000000ab1e377f0f1fffdb5eb870ffe1c7f9101f5f00049428fbf403c707feabfff55f255ab56affd580e4e078730212d1a3c7888f1d1b77fffbfffffffffffffffdfffdaaaa8550fffaa54a803ffff2343c39e0097851e3c6078ec
  | 0, 13 => 0xffffffffffffffffffffffffffe80554000480000000015600f10199a88a25122cd9aab368005fc001ffe055aa0007f800f3c62666b3009cc8b366a0cdb5c8d0f0e78025e1478f181e3b3ffffffffffffffffffffffffffa03fd0001faa55fd5007ff0
  | 0, 14 => 0xe4d078728312f1e3c78ccf1c1c8d0f0e28024a1478f001e3b124abfe0ff0e3f80fe03c3f87ffffd550aa1ffffea95007ffff4407c78001b54abf7e00f5e09255ff07f8415405501e1543cf39999a44027366cd980336d5f201110001faa54a95006ef0
  | 0, 15 => 0x3ce6666b3289cd9b366aacdb49255ff07f877fd57f55e1fdfefbddddfeeffffffffffff77d1e6233351144e6cd9b35566d0e4687823c012f0a3c28c0f1d8363f0f19fbda5cb870eee1c5cf1888884402732244880336d00002aaf55e0000156aff8000
  | 1, 0 => 0xffffffffffe4ab56ad5ffab1fb6555502a87ffd52a5401fdfffd01fff000fd52afffc03ff849156aaeaa1faa55fff802a7fff407ffc00240002ad500ab01fffffffffffffffffffffffffd101b1a0006d52addb803d78004aaaaf55e000ab56aff8000
  | 1, 1 => 0x492aff83fc38fe03f80f0fe1e78c4ccd2201289166cc019b6b6effff7fffffffffffffffbffe203f3c000daa55fbf007ef0e4f868634212f1e346888f1d879c0ccd604138b166cd119b6393e1e1cf0c02850a143328466ddff765bb5fffffbb7557f7f
  | 1, 2 => 0xe4407d7eabd250a3efdfff1c1c9a0f0e50625e3c78f199e382d3d1d1ee8e6ff7efdfbbb57c5b7ababfd5fffffffffffeaf86d6aaaa15400000000000ab1e9255ff07f871fc07f01e1fc3d24aaaa0550effaa54a803fbff27c3c39e18978f1e3c6678ec
  | 1, 3 => 0xe4407870001250a3c7800f1c1c9f0f0e78625e3c78f199e3b228cd985cc53b319cc66973157fea9550001ffffea95007ff0492aaa815400000000000aa1e377f0502a85b5eb8204001c7f9101e1ca0c49428f1e333c701e7333359944e6cd9b35566da
  | 1, 4 => 0xe4f87873c312f1e3c78ccf1d9252aaabd57ffffffffffea9c2f901ddf000b5122efdc033683ef77ff5ff5cffcdff37d7fdfff6afffffc24aa02ad5f0ab1f49e0e0e70625e3c78f199a3a36cabff7ff0fffaaffffc3fbfc94aaaaf55fffffffffffaa70
  | 1, 5 => 0x492afa83d438fe03d00c0fe1e9255f502a871fc07a0001fc3d66baaa0550e7fe6548803faf9e7331318904e6cd8b14466daff6aaaa1543f54a952a00fffffe80fff8007ea957ffe01ffc2f3d88884406ff7e54a80377d7fffd550aa1255aa00000558f
  | 1, 6 => 0x492afa83d438fe03d00c0fe1f7daaeefd57dbdfbf7efff9b4393e0a085004bc7850a003c760d83c1400a16870e081000713ff407ffc003f54abfff00ffe02108889445139b366cd54894124aaaa0550effaa54a803fbf9e2033340004a2459b30066d0
  | 1, 7 => 0x24405522a838fe03f80f05501ec80faf8007ea957ffe01ebc24a55557aafdbefdfbf7fd43076a03ff800192851f7c007de0b6d5557eabc40156ad5ff010186003328006c2041932006480f3ff99afff27bf7cd9bff36fd2703839810968d1e3c4468e8
  | 1, 8 => 0x3c6222211009cc8912200cdb49255ff07f851dc07701e1dc3ed901d5f000fd52afffc035787e7f3f3df9cdfefdfbf777efeb6d5007c03c701fc07f0f01e1c9a0f0e50625e3c78f199e380f101ddf00025122efdc03368005fc001ffedfffea957faa7f
  | 1, 9 => 0xffd57ffeabfffffffffffffe1ffff5542a87ffffaa5401ffff93e1e08f004bc78f0a303c7624957fc1fe1c7f01fc0787f0fedfaaaa1543affe152800ffde8050f0078021e00780181e03000000000006d52a54a8015385b6a803e01e200aa02a878080
  | 1, 10 => 0x3ce6666b3289cd9b366aacdb5ffaafffd57fffffffffffffc2db540080001c07f00a800078005fc02fffe055aa02aff800ffff82aa1403ff5e952a00fff892555502a800000000001543f0c66665335d8c99326554c92db6a803e01efaafeabf87aaf0
  | 1, 11 => 0x518cccca6689cd9b366aa66abedfafaffd7edf7efdfbffe3b3ffffffffffffffffffffffffffffd550aa1ffffea95007fff3c40777eabc9448bbf7ffcda0dad55542a836a952a5401fffd2655fe000fe1555fe003ff8076fd5550aa197df0a14007def
  | 1, 12 => 0x3ce6666b32808912244aa8915ffff5542a87ffffaa5401ffff6c01ff7000fd52afffc03fb85f203bbe001faa55fff806ef0f4fc7c7be39bfdfbf7eeef5f9c8d050428025e14285001e3b10efe261fff92ad50207fc8879e7ffbbfffe4f7efdfbffe6df
  | 1, 13 => 0xdbbfaa815424ab5400000aa1fffccddd6657fbb76edd55ffe8910155faaf00000ab57fc0406ddfffc1fe1ffffffd5787f7f492aaa815438fe0150000fe1edad5ffffff8000055abff563cf399988cc027366cc8a8336d7ffffffffff6f7efdfbfff7df
  | 1, 14 => 0xdbbfffdd543ffffffff00feffc8d0f0e28025e1478f001e3b06c000a0000b41020408003881e2033340004a2459b30066d0ff6aaaa1543f54a952a00fffefbdd5542a853df3224401df7cf3988884402736644880336d727c1696b46978f0b5699f8ec
  | 1, 15 => 0x95555eabc00156ad5ff000092555502a851dc0220001dc3ef90199a000fd52addb8037781e7011108004e2c48910066d82440002000000000000000101b77fffbfffffffffffffffdfc0efe061fff92ad50207fc087f27c3c39e18978f1e3c6678ec
  | 2, 0 => 0x492aaadd57f8fe015550ffe1e79ff4442a813dfba244019b7e4251516a8e6ff7efdfbb9538494a8000001ffffea95002a70e4407870001250a3c7800f1c079ccccd665253264c995532abfffeaa8550fffff54a803fffe05c3c29e18978f1e3c66786c
  | 2, 1 => 0x2440002000000000000000100fbdd5542a873ff32a4401ff7c2089980cc023300cc028330500002a81541c7f01fc0782a00344064680009448b36600c5a09255ff07f871fc07f01e1fc3f6cabff7550fffaafffc03fbfbef77ff5ff54f7cddf37d77df
  | 2, 2 => 0x492aff815438fe03f8000fe1fec80faf8007ea957ffe01ebc124abff7fffe3f80ff57fff87f6fd7ff9ff9d7ff1ffc7e7fef7c687e6bc019f48bf66c0fdb9b77fffbfffedf7efdfbfff5bcd39191ac8a27366cd9aab16c32743c31e10878c1e306478cc
  | 2, 3 => 0x492aff815438fe03f8000fe1f79ececf76737fbf7efdddbbebfffffe8ff0ffffffeabc3fff80002aaf55edaa55fffffaa70dbbfffdffffcff57fd5fffe1ffffffffffffffffffffffffff0efe220550daedd102000c97fffffffffffffffffffffffff
  | 2, 4 => 0xe4f878714012f1e3c7800f1d84fc3c3ce1cc9870e1c33387240001557aaf00000ab57fc00036b57fffffe0000156affd58fffffffffffe4ab56ad5ffab1f6daa00fd578e03f80fffe03c3fd01fff00090000ab5402ac024957fc0aa1c7f01fc0007f0f
  | 2, 5 => 0xffffffffffe4ab56ad5ffab1e7880ccd0001289166cc019b4002ff55755002ad5ab5400007a4957fc0aa10550154000550f492aff83fc30fa03e80f0fa1fb655ffbff87ffd57fffe1fdff93e1e1cf0c4bc78f1e333c7636f57ff1ff1c7fc1ff07c7fcf
  | 2, 6 => 0x6dd52aa2abc0ab54000ffab01fe80554557fea952a55ffffc24a55557aaf92ad5ab57fc0007ffffffffffe7fabfeaffff8fff407ffc003f54abfff00ffe1b77fffbfffffffffffffffdfd24abfe0ff08eaaaaaabc2abfeddfffeffffe7fabfeaffff0f
  | 2, 7 => 0xffffffffffffffffffffffffe9255ff07f877fd57f55e1fdfff399f9ecca6f76efdfaabf7d6ddfffeffffffffffffffff7ffcfe2a21501bfdf952a00fdfdffaafffd57fffffffffffffc00001557aaf6d52afffffd5387fa03ffe001faa55fff807ff0
  | 2, 8 => 0xfffffaf1543fffffd7a00ffff6daa00f8078a03b80ee1e0343dbf5f5ffaffffffffffffd7e40482829418978f1e3c662860ffffaaa3fffffffd52afffffe017f0002a80156a800000003efbddddfeefb7bf7efdfff36d64dd7fe9ff9d7ff1ffc7e7f6f
  | 2, 9 => 0x9295555eabfffffffffff54e07988ccd445139b366cd559b43fdabfffff0fffaaffffc3ffff27c3ebff5e978f1f7efff8ece4ffa8215412fbf542800f1de79ccc4c220139b362c4019b684c1606303394087021c4c088f27ffc39ffe97dfbe3c7ff8ef
  | 2, 10 => 0xfffffaf3d73fffffd7accfffffed5fffff87ffd57fffe1fffffd01fffaaffd52affffffff81e7333359944e6cd9b35566daffffeeeb76bfffff76eaaffffffff5542a87ffffaa5401ffff93e1f5ff0c4bc78fbf733c761e7333359944e6cd9b35566da
  | 2, 11 => 0xffffaaa1543ffffd52a00ffffdbf5ffe7fe65f7c7df1f9f7bfff99fffccaff76efffeabffd61844cca661b191064ca81925e4f87873c312f1e3c78ccf1d9c9fff0e7ae25f7ef8f199e3bf93e1e1cf0c4bc78f1e333c760d83c3c61e76870e1c3998713
  | 2, 12 => 0xf6f87d7fc33ff5ebfffccf5f9edfa5042806df7ea85001e3b3fd01ebc000fd52af5e803ff87e203d38000daa55ebd007ef0492affdffc38fe03fd5f0fe1fd9f4fce7e635fbc7ef1d9fbbb9101e1c0006d52af5e803d7824957fcbfebc7f01fc8faff0f
  | 2, 13 => 0x2a8003fc00aa00000f0001e488000400036a952a5400abc06c1f5f7affb4387af5ffc389ffeabfff55ffffffffffffff0492aff83fc38fe03f80f0fe1e9255ffbffff1fc07fabfffc3fffffffffff92ad5ab57feac7eddfffeffffffffffffffff7f
  | 2, 14 => 0xff407ffc03ff54abfff0fffe16daaaafd57c956ad5abfe0203fd01fffaaffd52affffffff8000028294180000142866000000bf8003ffc0ab54000ff001f6daa00f8078e03f80fe1e03c32ceffe5ff5fbf99fe67d7f97a4dfffc1fffc7fabfc07fff0f
  | 2, 15 => 0x3cffe66bffc9efdf366ffcdbfffffffffffedf7efdfbfff7bcf18999acc027322cd9a8336d727c1411e18978f0a146678ecfffffffffff6fbf7efdfffbdffffffffaa87fffffffe01ffff6effff2ffafffffffbbebfbffffffffffffffffffffffffff
  | 3, 0 => 0x9295555eabfffffffffff54e0b65fff1ff9fbfc3ff0fe7fc7e93c1c1ce0c4bc78f1e3334747ffffffffff255ab56affd58ffff87fffc33ff5ebfffccfff986331100886c64c8810006497fd01ebc000fd52af5e803ff876fd7fd1fe197df1f54787def
  | 3, 1 => 0x18a6664b3289cd9b366aaccb4b35dff97fd73ff37fcdf5fd7fffffffffffb7bf7efdfffbef92200010000000000000000807cee7e6bf299fd9bf66eafdbdfe80fff8007ea957ffe01ffc124abfe0ff0effaafeabc3fbf8000000000000000000000000
  | 3, 2 => 0xc3199890c5363264c1844324bfe8ffff879febd7fffe67ffcc000000000061500540001500122000100000000000000008082110014014600640190500400000aa0550000005501e00000481400300334107041c0c1087ffffffffffffffffffffffff
  | 3, 3 => 0x1b0787803c2d0e1c382300e27b77fffbffffdffefffbfffdbd24abba0dd023300cc0283b87df7bb335995fffffbb7556efa3c4066680009448b36600cda06c8a0058018a003800e060240f10199a0006d52addb8037787fb57ffeaa1faa55fff807fff
  | 3, 4 => 0x3ce066690009c58b36600cdb16daa00f8078e03f80fe1e03c0f39999acca6f76eddbaab77d000000000004a244891002250ec407e70001a54a3f7800fdc1ffff5542a87ffffaa5401ffff97e3e3cf1c4bc78f1e333cf6a4955541fe1c7f00a80787f0f
  | 3, 5 => 0xb6d50020003ffffd52a0055e1fe80fffd067ea957fff99ffc00c0606103190081020444080fa623e3d114deeddfbf557af000bf8003ffc0ab54000ff001e9255ff07f851dc07701e1dc3fffffbba550fffffddb803ffffea03ffc001daa55fff007ff0
  | 3, 6 => 0x555eabc00002ad5ff00009255ff07f873fd17f45e1fd7f93e1e1cf0c4bc78f1e333c761e7ff335bb44f7ef9b35566dffcf87e7bc31bf5ebf7eccfdf8014c00066501122000154002bfffffff550ffffffffc03fffacd77fe5ff54f7cddf37d775f
  | 3, 7 => 0xc3199994cd763264c9955324bb775ffbffe7fffd7ffff9fdfcf3dd99aeef27bf7cd9bff36d61888cca44bb193264caa9920ff6afffd543ffeabfff00ffff93755502a875ffc2a5001fdbc0000445225000002245540000d8003c6001682041c3800710
  | 3, 8 => 0x950002abc0ab54000ff0001fe80ddd0007ea956edc01ffc24a55557aafb7bf7efdffd1287ffffffffffffffffffffffff3ce622211009cd9912200cdb5e9f850428037fbf2a5401ebf3fdabfe8ff0fffaafeabc3fffa4801540001c2a00a80007f00
  | 3, 9 => 0xb6d5007c03c701fc07f0f01e16daaaafd57ffffffffffeabc2db5401c00c1c07f01e830078005fc001fe0055aa00078000f41bf8883ffc0ab54000ff221ffe80ffd0007ea957fdc01ffc393e1e1cf0c4bc78f1e333c7676313f39980d6e51fbc507eea
  | 3, 10 => 0x24400020000300a802a0001e1fe805540007ea952a5401ffc3fd01fff000fd52afffc03ff8727c3e3df1c978f1f3e7778ec9295555eabfffffffffff54e0dad55542a800000000001563ffd01fff000fd52afffc03ff852683839418978f1e3c6668e0
  | 3, 11 => 0xffffaaa1543ffffd52a00ffffc9f0f0ff87a5e3c78fb9fe3b3fffeaa8550fffff54a803fffb6b55550aa00000000000558f6dffaaa3ffc0ab54000ffab1e79ccccd665139b366cd559b68ff9f9fbcfbb73e7cf9eef3edfb7c3ebfe19b78f1f7ee678ec
  | 3, 12 => 0xedfafaf3d712f1e3c78ccfbde0000000000000000000000003b3e9b88dc06bf78dca283f7724957feffff0550156affd50f6d402aa0001b54a952a00ffe00000aabd578000055abfe000393ebe1cf5c4bc78f1e333c778000000000090810204000820
  | 3, 13 => 0x492affcbfeb8fe03fc4fafe1ffed5fffaa87ea957ffe01fffd26fffe0fff82ad5aa03fea8780154000aa00000000000000fdbbffad3d73fffffd7accfeff7c80eef8007ea957ffe01bbc393e1f5ffaf4bc78fbf7ffc762084444022090810204001925
  | 3, 14 => 0x1b07878c142d0e1c387000e2679ccccd66537bb76edd55bbe8910001f00f0000001543c04036b55550aa0daa54a95007ffffffffffffffffffffffffffffc9f0faffd7a5e3c7dfbffe3b3fffeaa8550dbefd50a003ef780000000000daa54a95002a70
  | 3, 15 => 0xed407ff0003a54a3ff800ffc0b35ddd96ed73ff36ecd55fd7f93e1f5cfac4bc78fbe3f3c76659dffcbfebb5d3374cfadd2f3cffa223ffc9efdd122ffcdbefbddddd6ed73ff36ecd55ff7fffffffffff92ad5ab57feac7fffd5550aa1ffff4a95007fff
  | 4, 0 => 0xffffffffffffffffffffffffe4880004000000000000000203fdabfe8ff0fffaafeabc3fffecdf7fedffddfffdfff7f7f7ffff87af3c33ff5ebd7accfff9b77fffbfffffffffffffffdfc025400000f0005500003c0006ddfffeffffffffffffffff7f
  | 4, 1 => 0x492aff83fc3bfeabfaaf0fefe3600afb8005a08157ae001c424a1155788aff76efffea9538494aaaaf55fffffffffffaa70492aff8154385403f8000fe1e9255ff07f851dc07701e1dc3cf189988cc027322cc8a8336d494aaaaf55f255ab56aff8000
  | 4, 2 => 0xffffffa1543ffffffaa00ffffffff5542a87ffffaa5401fffffd01fff225fd52afffd57ff87fa03ffe0016a245dfb8077d03cfe666bf389eddb366eecdbc0000aab8000000055aa00000393e0a085004bc7850a003c767fa0fffe063fab57fff88fff1
  | 4, 3 => 0xbed5777eabfffffffffffdde16daa00f8000e03f80fe0003c2db5401f00f1c07f01fc3c078005fc001bb4055aa00055000f0000555eabc00002ad5ff0001c9f0f0e7d7a5e3c78f1ffe3b36efffe0ff0f3fd5fe03c3f878000000000000000000000000
  | 4, 4 => 0x1b07878c3ced0e1c387330e2649c0c0c604138b162c5118b636effff7fffffffffffffffbfc94aaaaf55fffffffffffaa7000bf8003ffc0ab54000ff001fc9f5f0e7fe25f7c78f1f9e3bc000001700f0000001543c0007fa03fff541faa55ffff87ff0
  | 4, 5 => 0xff407fa0003f54abfaa00ffe1fe80fdf0007ea957efc01ffc3ff54aa8000fffff54a803ff87e7f3f3df9cdfefdfbf777efe0000555ea8000002ad5f00001ffff5547fffffffaa55ffffff6cabfe0ff0fffaafeabc3fbfa184c4c226320102040889105
  | 4, 6 => 0x1b06078c30ad0c18387220e240170000786014280001980033f101b9a0006d52addb803f78005e8001f5e055aa0007f800c00000000001b54a952a0054e1fffffffaa87fffffffe01fffe4aff557fff92ad5ab57fc007a4dfffc1fffc7fabfc07fff0f
  | 4, 7 => 0xffffaaa1543cff5550000ff1e9255ff07fff1fc07f01fffc3c02fe000fff6ffff54abfd53fbef77ff5ff5055895627d558ff6fd7d7febe4ab56ad5ffa119ffffffffffc956ad5abff563ffd01fff000fd52afffc03ff87fa47ffe221faa55fff807ff5
  | 4, 8 => 0x492aaa815438fe0150000fe1fcff3f3ef9eede7cf9f3bbe7b524abfe0ff0e7f82fe0bc3f8fffffd550aa1ffffea95007ffffe407f7c003f54abfff00fde079eeccd667939bbe6cd5f9b6924abfe0ff0e3f80fe03c3f87c94aaaaf55fe7fabfeaffaa00
  | 4, 9 => 0x492aaa815400000000000aa1ffffffffaa87fffffffe01ffff93e1e08f004bc78f0a303c767fa03fff55ffaa55ffffffff0000000000000000000000000079ccccd665139b366cd559b6b6efffe0ff092ad5aa03c2a87ffacfffe66bfbb77fffaafff5
  | 4, 10 => 0x1084554aaab9ff9bfe6fa54a1fe80f540007ea957a5401ffc2db540080007d57f54a8015787b6abebf55ffffffffffffaf0492aff83fc38fe03f80f0fe1fedfa5042807ffffaa5401ebf2fbddddfeeffffffffffff77d7fffd550aa1ffffea95007fff
  | 4, 11 => 0x7deeeeeb7689cd9b366aaefbe58c444422000000000001122b93e1e1cf0c4bc78f1e333c7624957feffff0550156affd50ff6402820003f54a952a00f5e1b77fffbff87ffffffffe1fdfe4801557aa0fffaaffffc15387fa01550001faa54a95007ff0
  | 4, 12 => 0xf6407d7c003f54abfff00f5e1252aaabd57ffffffffffea9c166bbff2ffa82ac4ab13eaa87a4957740aa1c7f01b80007f0f000780003cc00a14000330007fe80fff8007ea957ffe01ffc2db540080001005500000004036b55550aa00000000000558f
  | 4, 13 => 0x3ce6777fbbc9cd9bbf7ffcdb5ffffff47f87ffffff55e1fffd24abff7fffe3f80ff57fff87ffffd550abfffffea9507fffffffffffffffffffffffffffffdad5ffe7f875fd47ff1e1ffbffd01fff000fd52afffc03ff8126a801001e000aa000078080
  | 4, 14 => 0x92955502a83ffffffaaf054e08211110088000000000004416f90199a000fd52addb803778727c3cbbe5a978f1e7ceef8ecfffffffffff6fbf7efdfffbde0000000557800000001fe0003ffffffffff92ad5ab57feac7b6b55550aa00000000000558f
  | 4, 15 => 0xfffffffd5424ab56ad500ab1ffe80d5c0007ea956ad401ffc3fd01fff000fd52afffc03ff87fa03ffe001faa55fff807ff09295555eabfffffffffff54e1fe80fff8007ea957ffe01ffc2f3d9c9ce4c6ff7ef5eb3377d005fc001ffe055aa0007f800f
  | 5, 0 => 0xbef7666b32adefdf366aacdb5d9f45442a035fbc2a5001fbb8f31199a88a27366cd9aab3687feabfff55ffffffffffffff00095000003c001540000f0001fe80fff8007ea957ffe01ffc3f7faaa8550efffe54a803fffa4957fc1fe10550154078550f
  | 5, 1 => 0xff407ffc003f54abfff00ffe09255ff07f871fc07f01e1fc3efbddddfeefb7bf7efdfff36d618cccca66bb193264caa9925fffffffffffffffffffffffffb77fffbfffffffffffffffdfe4a55557aafffffffffffd5381e7333359944e6cd9b35566da
  | 5, 2 => 0xe4f828214012f1e142800f1d89255ff07f8415405501e1543fffffbbaddafffffddbaabfffe10c8c8a64bb193264caa982400bf8003ffc0ab54000ff001e79cfccd67d939f3e6cd779b6f6cabff7ff0f3f80ff57c3f87fff33fff995feeddfffd57ffa
  | 5, 3 => 0x6d6affa3fc38fe03f80f0ff1fffffffffffffffffffffffffd24abfe0ff0e3f80fe03c3f87fffffffffffffffffffffffffff407ffc003f54abfff00ffe0017f0007ff8156a8001fe003c00000000000c02a00a8000387ffffffeaa1ffffffff807fff
  | 5, 4 => 0xbf850fffc0ab54285ff001e0000aabd578000055abfe000002fe000fff02ad50003fc007a4957fc1fe10550154078550f000000000000000000000000000550002a800000000000003c02f8000fce02a540003b80077ffffffffffe7fabfeaffff8f
  | 5, 5 => 0x1b54a952a0054e1b655ffbff84954055abe1543db500aa800000000000002ac024957feffffdff55fffffff7f00000000001b54a952a0054e1ffaafff8007fffffffe01ffc24aff557fffffffffffffd53fffa03fd0001faa55fd5007ff0
  | 5, 6 => 0xbef7777fbbe4ab56ad5ff891400000a185180000050a660003b7ebebcf5c4bc78f1e333ef79e733bb5dd5cffcdff37d6edadbbfffdfffffffffffffffeffffffffffffc956ad5abff563edb5555faafffffffffffd578494aaaaf55fffffffffffaa70
  | 5, 7 => 0xfeff7f7ffbffffffffffffdfc0000889445000004489540003ffffffffffdbefdfbf7ffef7fe7f3d39e98dfefdebd667efe7deeffa3fc39ff9bfa2f0ffbffff5fffffe7fffd7ffff9ffffb7e1ffcf0cebd78ffe333ff67b7ebebff5ffffffffffffafc
  | 5, 8 => 0x1205050c28ed0e1c387330421252a00b8078e03f80fe1e01c30c6666533590891224554882ffe83fff419ffaf5fffe67ff0fff87fffc324a142ad5ccab19ffffffffae7ffffffff99ffffb7ebffcffce3fd0ff43f3fc7f27c3c39e18dfaf5ebd667afc
  | 5, 9 => 0xfffffaf3d724ab56850ccab1fdbf5ff47f875ffc7f51e1ffbfff98aa8440ff76e54a803ffd600c0c086089183060c221824fffffffffffffffffffffffffedfaf0e7867fffffaf599ebf3ffffebcf5cdbefdf1e333ef7fffffffffffa7dabf6afffd8f
  | 5, 10 => 0xff687fffc03ff4abfffc0fff949a000e0060403c00f0180383ffffebcf5cffffff5eb33ffffe7f3f3df9c4f6eddbb7776defffffffffffdffdfff7ffffbffffaffffd7ffffffffffffff2d90001f0001c02a01fc000787fff3ffff9dffefdffff77ffe
  | 5, 11 => 0x9295444a22bfffff76eaa54e1ffc0fffe047fab57fff11ffe3ff99fff440ff76efffc03ffd7fffffd1fe1ffffffd5787fffffffffffffffffffffffffffff9fcdcd6e537fbf6edd55fbfbfffffffffffffffffffffffffeff7ffdffddfffdfff7f7fff
  | 5, 12 => 0x1250a14280050c1ffffffffffffffffffffffffc6c1e1e30f3902850a14cc281fffffffffffb7dfbf7efffdeffcfe7e7bf380a952a54eea91ddbf5f5e7ae75ffc7af199ffbefb99ddfccaff76efffeab77d7ffffff9ff9fffffffd7e7fff
  | 5, 13 => 0x7d407fe80039548bfe600ffa1fff0ffff866de3c7dfb99f7b3ffffea8f50ffffff4ab03fffedcabfef55fffffffffffff70ffffffffffffffffffffffffffff0ffff867febd7fff99fff3ffffffffffb7bf7efdfffbefc9482aaf419ffaf5fffe62a70
  | 5, 14 => 0xff407ffea83ffeabffff0ffe1ffaafff8007fffffffe01ffc3fdabfffff0f3f80ff57c3fc7fffff571ab1fffffab5447fffffffffffffe4ebd7af5ffeb9f252a0000004956a8000000003fffffffff0fffffffffc3ffffffc3ffea01ffaf5fff807ffc
  | 5, 15 => 0x41089980cc303200c8050320bffffffffffffffffffffffffffffffffffff3fd5ff57fffc7c94aaaae001ffffffff802a70ffffffffffffffffffffffffffffffdf7ef7fffffefdddfffffd01fff000f1500ff5403fc07ffffffffffffffffffffffff
  | 6, 0 => 0x3ffffffffffffffffffffffffcd5bbbafddfffffffffffee7affffffa3fc3cff57f80f0ff1fffffff47f84956ad501e1563e480155700090000ab54000007ffffffffffe7fabfeaffff8f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 99 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 99 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 774 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 774 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 774 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 774 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 13 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 64
  | 7 => 376
  | 8 => 169
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf64cde2af332014bedcb8aa4ec01f55aea15d26be1390b56d78e3d8dc3839638b744a18eb6bcc1a5b4be9489b0165148af322db4abd9a06eaa75e003a2fc736ba1d039e39fe02b179aef8e7b99ae75c4982d86b7968a13cd94183297885eb33c85968ae175a14cd671c0fdb4714e5cbe6df368446aebe5e568005f17660a5a445feaa5b75e1f13085cd8c3a459dc7d0d55ea1666533dd2ab4c68bc3247571cdb465440a83b619abb3368e0b2302b01d42d1375a92bd70ed52a8f57ae29bf8d372964e0a22493e8a921b3d72d218fbbfe1393382d10fac5e31063ffc60aa1501209dd5c2c091b174107fafcfc06dcce9a0440b53f01f2ba4a019544c6011f1a86
  | 7, 0 => 0x1838238b17c643f817b4472e16db87d51634d81614ea121414a7a45913f7d325130cb9c812f79db512ba189012344f22122445001221086011ed677b1137c77610e7aa0c101383e80d69f8b30d4096dc0d16d6460cff68d80cbe7aec0c7697f70c51f0e90b9cd77b0ac65b250aacf1fd0a8dbed60a373a720a27a3d709c48322098bc15f0975d7d2091783d6090035de0894833f07c4f17b079798d6074f5184074862a906ec477606d3d5a7060a6a3f05f79f4605d2cba305adbcb6057d9fd9057547160562d82e0508f76c04f27c6e04bc78390469870f045d2b9c04597f0c039d8bc802cd2a110285c8da027d3c050268aded00fe0bba00ddacaa002bd691
  | 7, 1 => 0x3583e4e034fe19b3342ef2dd341521d8335a973e32f7a62632dee432327e91ab32607e9c31e788883061e1e030166e862fc206492eecde952e44bd4a2e06bcc32db8c1c32d4b4a562d3c4e342d2626e52d0125432cdd6e902ca25c9e2ca043cc2bb7946e2ba14e5f2b03ffa729d8b8d1294e8bb328370b7227b71d742795f4ba276c2f1927531fb926cf67d32592bbe82543d5b825302d0b24d2d63e23f4142323d66c0123981680237cdf752362218521d7fe3c21704206213bcf5820e552502095c482208cecac202c095d200d1e751fd4b6831f150aab1e1e5e521d9eec041d4dc92b1c9b82401ba8c3501ad303bf1acd78dd19a372361931313f18fa9369
  | 7, 2 => 0x5aa9b1995a85d80d59b50b9859b2f5d359775ad45908c12d588dd5fc5756bf3656e49f115522912154f0ea98548979ee5459f5dc543f07e953f4d42853877f185347aaef52d7e4e851fa356a51b27c0b51057281508cd7fe508cb8124fee32ef4f794c924f0c11624e28f4034dcababa4d51dbb64cca61154c0c4f124acb698b4a9105ab4a4638e346f7d7e6466083eb461e398f44b8afa1449cab7f43c02be142b550e6421dfd19420439e541c9edef4127fb8d3fa088523f30f0a73eb9fe2e3db5a0413d79f0be3d53b7463d459d153cef233b3c5a87423c3132a73abf5c353a7ddcbe3a13611739c351b339b58883393eacb737235dc336fff84636c87d19
  | 7, 3 => 0x817774a2814b900080685adb8031dae5800163fe7fefb15a7f34ac6f7f16c98d7e5932237e36f1407d6d98b07d3698b97d0305217bfd909a7b5378e87b3c6fc47afae5a77ab356f07a7d515178273e62779c153b7566af2774e57383744b2fc673fad5ba731dec59728c1df77261ed7972311bb1719899b9711855a5705096566fea429c6df22b9e6dda5a656dc9ac696d9071996d25bd346c15e9156bfb4b7e6bc73442687693c667fe6ecb679e9220679d2e7c65a071736478a43463e0daa3638280e96351ed8062feb19d62ccf2c46212ade961b8fef3617e618d6101f15c60f5c7d66007cc165f58cc9f5ec6fa7f5e542e935d81b6995d2251fb5cbea734
  | 7, 4 => 0xaffadb47ae68b58cae42d19aad3c9579ac013418abb50bbfab5e0574aa66fef0a7ce4ed5a64d94fea5131d6fa46037bda454e127a2b7fc6fa28f9fb3a20951b7a13f0550a11191f4a00816c69fd188aa9f1ecaed9ee8402f9ec525f09e937c8b9e57715f9e2165459cb6c4159c3bf0219be8896a9b69b2ca9b3bcf879a3a2cdd9a1f044198cd05709751a6df97457b0a973c9ebe969f2afe95100f30950e478c93646bf093066217928f374991a252bb90bc018190a7af9c901edd428fe4f7088df3f5888dc0fb368b7973b78a6c67b389602e07890870db882df267846c584a84408b8684288f3783e6ada883b5fb2483b1fbbd8269d182823aeeab817ed133
  | 7, 5 => 0xfcd99326f9b23920f905cab7f882ce78f70c3badf6934b7bf6819ca5f1558e16eefdf988eca7257ee8d49d57e835be74e5d9d306e53c10bfe43165f4e2989782df293675dedfcd84decb2c9cdeaecad4de6f68a2dc1e7956da925f1dd7fbababd7eadbc7d6dac6d3d58b596ad53e2f9dcfa4cb5dced66d1ace7fff8fcdea06cecddc2cc9cd88a925cafd8a14c9544dabc952a32ec6ebced0c4a4259ec3569fdbc219a844c1fdc12dc16ce0f6bfc0ef26bebb03bdbe31eb63bd5deb7cbd57b953b9a197a3b885cdbfb840d969b6b87180b2ab3aa7b257ff9eb12b8a76b0a26912
  | 8, 0 => 0x3d4653de3b833cf43b7a38d33ad1ad2e3a93fdb63a5d6d8d378e462f375cae673674907335758c3a353ad8eb34b61b2131cd2cc22efd20052eaf12402dbc729b2c15bd4a2b44983c298a64c92946da27281f543524ebbc022337f35b22a83ace227957f721bca9591dedaf2f1b5837d81a0a90471a017ca41795e897165c071915d593211583786213753dcd134c04e31203cd3d11f56dd8113370610fccaf800f3fa5900f2555520ebc67fb0e0eabe20e0815b50dd52f760d82bce40c0d30c80a318f1509d68ccf089092cb0833f08107db97c8074f616d05dedabf053879fc04d926380449746d03b7b6530373a72902aad2c502364b0c00e490f200e34df1
  | 8, 1 => 0x8e6174548dbb17a38cbc55858af523a28a1e349e87eccaff8552cf1785096e7584515c62835820f581c436db7d7af2fe7b9511f57a73dcc5762e800a75835276757c98e9748f851c73f5bfea73ce2ab671df6540701cc08b6ffad12e6fe334a96fdeeb236fc605806be756ea69dfb6346992b6f7687be4eb686b79bd65b7cff064fe0ced62c0d36d61ea5a3f6123ef47610435b360e2837260800df659d44cdb586cdc5d57071c3856f6dacc563eb45255ca6f1f53064a725169f3c250a5f51e4d0926484b68370a493fdda9475dbbe84732c7a146710d20455186bb4518904743007ac441063c8740fbaa5140c7e7073ff68f7c3e95daab3dd234a33d5b3878
  | 8, 2 => 0xff1600c5f4062968f0cb414aefced22eecdca221e04b7191def13f23d9ce1a0cd7202886d5785759d33ae6d7d0a04b2cccaea0ebcaea6e3dcad798a1c5d12534c3c94e1ec2838668bffa6377bf5373f7bc493651b873dd03b2f317faad236b49acd12ef0ac905a35a873edcca787170ba390573ea31aba40a2801d8d9f665d639e6b37349c2db84899a889eb98cdf0cd95cf9faa95a5e4029422854892e93b1e9222e770
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x8010080100c81018010280100c8101c810180102c8101c81018010080102c8101c810180100c8101c81018010280100c810180102c8101c8101c810180100c8101c8101c810180100801008010080100
  | 6, 1 => 0xc8101c8101c810180100c8101c810100001c8101c8101801008010080102c810180100c8101c8101801028010280102c8101c8101c810180100c8101c81018010280102c81018010080102c8101c8101
  | 7, 0 => 0x100002000010000200002000000000200002000010000100002c810100002000000000100001000010000000002000020000280102000010000000000000000000100001000020000200002
  | 7, 1 => 0x2000008010000001000020000000000000000000200002000020000200001000020000080102c8101801020000100001000020000000002000000000100002000008010200002000010000200000
  | 7, 2 => 0x8010000002000020000180100000000000000001000000000200000000020000000000000010000200001000010000200001000010000100000000020000200000000010000100000000010000100001
  | 7, 3 => 0xc810100000000000000000001000020000000002000000000000001000000000100002000010000200002801000000000002000000000100002801020000200000000010000000000000020000000002
  | 7, 4 => 0x1000028010200001000010000000002000000000100002000010000200001000018010200001000010000200002000008010000002000010000100000000020000100002000000000100002c8101
  | 7, 5 => 0x2000010000000001000020000000000c810100000000020000100002000020000000000000000000100000000020000100000000020000000001000010000200002000008010200000
  | 7, 6 => 0x100002000010000200000000010000000001c8101000020000100001000010000100002000010000100000000020000100001000020000100000c8101000020000000002000010000000001
  | 7, 7 => 0xc810100001000010000000002000010000000000000010000100002000028010000001000010000200001c81010000000000000000000000001000000000100001000000000000001000010000100001
  | 7, 8 => 0x10000000000000010000200001000000000000001c810100001801020000100000000000000100001000000000200002000010000100002000010000080102000000000000001000010000100001
  | 7, 9 => 0x2c8101000000000200000c810100001000020000100001000010000000001000010000000001801020000200001c810100002000020000200002000010000200000c810100001000010000100002
  | 7, 10 => 0x1000010000100001000018010200002c81010000100001000010000100001000000000100001000000000100001000010000100002000010000100001000010000100001000000000100001c8101
  | 7, 11 => 0x10000100001000010000180102000010000100001c81010000100002000010000100001000020000100001c81018010200001000020000100001
  | 8, 0 => 0x200002000020000200001000000000000000000000000100000000020000100002000010000000000000010000000000000010000000001000020000000001000010000200000000000000200002
  | 8, 1 => 0x10000200001000010000000002000020000200002000010000200000000010000200000000010000200001000020000200000000010000100001000010000100001000020000000001
  | 8, 2 => 0x200002000000000100000000020000200001000020000000001000010000000002000010000200001000000000000001000000000000001000020000100002000010000200001000010000100001
  | 8, 3 => 0x200000000020000200001000010000200001000020000100000000000000200001000020000200001000020000000002000000000200002000010000200000000000000000001000020000100001
  | 8, 4 => 0x100002000010000100001000020000100001000020000100001000010000100002000020000100001000010000100000000020000000001000010000000001000010000200000000010000200002
  | 8, 5 => 0x10000200001000010000200002000020000200001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 1 => checkCutEntry dom_123 roots_123 7 s ws hint
  | 2 => checkCutEntry dom_126 roots_126 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_127 == dom_127) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 54 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 54 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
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
private theorem z6_672 : ∀ i, 672 ≤ i → i < 683 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 672 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 683 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split z6_288 (range_split z6_304 z6_320))))) (range_split (range_split (range_split (range_split z6_336 z6_352) (range_split z6_368 (range_split z6_384 z6_400))) (range_split (range_split z6_416 (range_split z6_432 z6_448)) (range_split z6_464 (range_split z6_480 z6_496)))) (range_split (range_split (range_split z6_512 z6_528) (range_split z6_544 (range_split z6_560 z6_576))) (range_split (range_split z6_592 (range_split z6_608 z6_624)) (range_split z6_640 (range_split z6_656 z6_672))))))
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
private theorem z7_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1776 : ∀ i, 1776 ≤ i → i < 1792 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1776 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1808 : ∀ i, 1808 ≤ i → i < 1824 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1808 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1824 : ∀ i, 1824 ≤ i → i < 1840 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1840 : ∀ i, 1840 ≤ i → i < 1856 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1856 : ∀ i, 1856 ≤ i → i < 1872 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1856 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1872 : ∀ i, 1872 ≤ i → i < 1888 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1872 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1888 : ∀ i, 1888 ≤ i → i < 1904 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1904 : ∀ i, 1904 ≤ i → i < 1920 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1904 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1920 : ∀ i, 1920 ≤ i → i < 1936 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1920 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1936 : ∀ i, 1936 ≤ i → i < 1952 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1952 : ∀ i, 1952 ≤ i → i < 1968 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1952 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1968 : ∀ i, 1968 ≤ i → i < 1984 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1968 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1984 : ∀ i, 1984 ≤ i → i < 2000 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1984 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2000 : ∀ i, 2000 ≤ i → i < 2016 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2000 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2016 : ∀ i, 2016 ≤ i → i < 2032 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2016 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2032 : ∀ i, 2032 ≤ i → i < 2048 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2032 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2048 : ∀ i, 2048 ≤ i → i < 2064 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2048 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2064 : ∀ i, 2064 ≤ i → i < 2080 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2064 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2080 : ∀ i, 2080 ≤ i → i < 2096 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2080 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2096 : ∀ i, 2096 ≤ i → i < 2112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2096 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2112 : ∀ i, 2112 ≤ i → i < 2123 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 2112 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2123 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 (range_split z7_496 z7_512)))))) (range_split (range_split (range_split (range_split (range_split z7_528 z7_544) (range_split z7_560 z7_576)) (range_split (range_split z7_592 z7_608) (range_split z7_624 z7_640))) (range_split (range_split (range_split z7_656 z7_672) (range_split z7_688 z7_704)) (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768)))) (range_split (range_split (range_split (range_split z7_784 z7_800) (range_split z7_816 z7_832)) (range_split (range_split z7_848 z7_864) (range_split z7_880 z7_896))) (range_split (range_split (range_split z7_912 z7_928) (range_split z7_944 z7_960)) (range_split (range_split z7_976 z7_992) (range_split z7_1008 (range_split z7_1024 z7_1040))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1056 z7_1072) (range_split z7_1088 z7_1104)) (range_split (range_split z7_1120 z7_1136) (range_split z7_1152 z7_1168))) (range_split (range_split (range_split z7_1184 z7_1200) (range_split z7_1216 z7_1232)) (range_split (range_split z7_1248 z7_1264) (range_split z7_1280 z7_1296)))) (range_split (range_split (range_split (range_split z7_1312 z7_1328) (range_split z7_1344 z7_1360)) (range_split (range_split z7_1376 z7_1392) (range_split z7_1408 z7_1424))) (range_split (range_split (range_split z7_1440 z7_1456) (range_split z7_1472 z7_1488)) (range_split (range_split z7_1504 z7_1520) (range_split z7_1536 (range_split z7_1552 z7_1568)))))) (range_split (range_split (range_split (range_split (range_split z7_1584 z7_1600) (range_split z7_1616 z7_1632)) (range_split (range_split z7_1648 z7_1664) (range_split z7_1680 z7_1696))) (range_split (range_split (range_split z7_1712 z7_1728) (range_split z7_1744 z7_1760)) (range_split (range_split z7_1776 z7_1792) (range_split z7_1808 (range_split z7_1824 z7_1840))))) (range_split (range_split (range_split (range_split z7_1856 z7_1872) (range_split z7_1888 z7_1904)) (range_split (range_split z7_1920 z7_1936) (range_split z7_1952 z7_1968))) (range_split (range_split (range_split z7_1984 z7_2000) (range_split z7_2016 z7_2032)) (range_split (range_split z7_2048 z7_2064) (range_split z7_2080 (range_split z7_2096 z7_2112))))))))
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
private theorem z8_736 : ∀ i, 736 ≤ i → i < 752 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_752 : ∀ i, 752 ≤ i → i < 768 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_768 : ∀ i, 768 ≤ i → i < 784 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_784 : ∀ i, 784 ≤ i → i < 800 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_800 : ∀ i, 800 ≤ i → i < 816 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_816 : ∀ i, 816 ≤ i → i < 832 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_832 : ∀ i, 832 ≤ i → i < 848 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_848 : ∀ i, 848 ≤ i → i < 864 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_864 : ∀ i, 864 ≤ i → i < 880 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_880 : ∀ i, 880 ≤ i → i < 896 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_896 : ∀ i, 896 ≤ i → i < 912 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_912 : ∀ i, 912 ≤ i → i < 928 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_928 : ∀ i, 928 ≤ i → i < 944 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_944 : ∀ i, 944 ≤ i → i < 960 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_960 : ∀ i, 960 ≤ i → i < 976 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_976 : ∀ i, 976 ≤ i → i < 992 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_992 : ∀ i, 992 ≤ i → i < 1008 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1008 : ∀ i, 1008 ≤ i → i < 1017 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 9 1008 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1017 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 z8_240)))) (range_split (range_split (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304)) (range_split (range_split z8_320 z8_336) (range_split z8_352 z8_368))) (range_split (range_split (range_split z8_384 z8_400) (range_split z8_416 z8_432)) (range_split (range_split z8_448 z8_464) (range_split z8_480 z8_496))))) (range_split (range_split (range_split (range_split (range_split z8_512 z8_528) (range_split z8_544 z8_560)) (range_split (range_split z8_576 z8_592) (range_split z8_608 z8_624))) (range_split (range_split (range_split z8_640 z8_656) (range_split z8_672 z8_688)) (range_split (range_split z8_704 z8_720) (range_split z8_736 z8_752)))) (range_split (range_split (range_split (range_split z8_768 z8_784) (range_split z8_800 z8_816)) (range_split (range_split z8_832 z8_848) (range_split z8_864 z8_880))) (range_split (range_split (range_split z8_896 z8_912) (range_split z8_928 z8_944)) (range_split (range_split z8_960 z8_976) (range_split z8_992 z8_1008))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 48 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_48 : ∀ i, 48 ≤ i → i < 51 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 3 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 51 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340282366918752725598661065264926294016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [4, 14]⟩, ⟨.and, [3, 15]⟩, ⟨.or, [9, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_102918__k11_aux

theorem PEqualNP.Outside.V_meta_102918__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366918752725598661065264926294016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366918752725598661065264926294016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_102918__k11_aux.upper, PEqualNP.Outside.V_meta_102918__k11_aux.lower⟩
