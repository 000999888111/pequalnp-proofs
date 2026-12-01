import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100108__k11_aux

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

def dom_113 : Nat := 0x30003000300030003000300030003
def goal_113 : Nat := 0xffffffffaaaa0000ffff000000000000ffffffffaaaa0000ffff000000000000
def roots_113 : List Nat := [xs256.getD 0 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_91 : Nat := 0xf0f0f0f000000000f0f0f0f
def goal_91 : Nat := 0xeeeecccceeeecccccc000000cc000000eeeecccceeeecccccc000000cc000000
def roots_91 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_115 : Nat := 0xf000f000f000f000f000f000f000f
def goal_115 : Nat := 0xffffffffeeeeccccffff000000000000ffffffffeeeeccccffff000000000000
def roots_115 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_117 : Nat := 0x330033003300330033003300330033
def goal_117 : Nat := 0xffffffffaaaaa0a0ffff000000000000ffffffffaaaaa0a0ffff000000000000
def roots_117 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xfeeefcecfeeefcecfc00f000fc00f000feeefcecfeeefcecfc00f000fc00f000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffffffeeeeececffff000000000000ffffffffeeeeececffff000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffffeeeeccccffff0000cc000000ffffffffeeeeccccffff0000cc000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffffffaaaf0a0fffff000f000f000fffffffffaaaf0a0fffff000f000f000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffffcccfcccfffff000fc00f000fffffffffcccfcccfffff000fc00f000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffeeefcecfffff000fc00f000fffffffffeeefcecfffff000fc00f000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_113
def pairsG : List (Nat × Nat) := [(16, 48), (17, 49), (17, 81), (32, 48), (32, 96), (33, 49), (33, 97), (64, 96), (65, 81), (65, 97), (80, 81), (80, 112)]
def r1sG : List Nat := [16, 17, 17, 32, 32, 33, 33, 64, 65, 65, 80, 80]
def r2sG : List Nat := [48, 49, 81, 48, 96, 49, 97, 96, 81, 97, 81, 112]
def mpG : Nat := 0xfff
def pool6G : List Nat := [36357994012720, 71610280259680]
def xsM : List Nat := roots_113.map (· &&& dom_113)
def goalM : Nat := goal_113 &&& dom_113
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x33225868
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc000c00000000000c000c0000000300000003000000030000000300008000800080008000800080008000b0003000300030000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 114 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x78c07366f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xafbd2f766fd4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_113 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_113 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_113 == dom_113) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_113 goalM u ys) : RunD dom_113 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_113 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_113 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_113 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_113 roots_113 goal_113 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_113 goal_113 := by
    have h0 : isConstB dom_113 goal_113 = false := by decide +kernel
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

end S_113

theorem low_113 : Lower dom_113 roots_113 goal_113 5 := S_113.noCircuit

namespace S_91
def pairsG : List (Nat × Nat) := [(2, 66), (3, 67), (10, 26), (10, 74), (11, 27), (11, 75), (17, 81), (18, 26), (18, 82), (19, 27), (19, 83), (24, 26), (25, 27), (25, 89), (64, 66), (65, 67), (65, 81), (72, 74), (73, 75), (73, 89), (80, 81), (80, 82), (88, 89), (88, 90)]
def r1sG : List Nat := [2, 3, 10, 10, 11, 11, 17, 18, 18, 19, 19, 24, 25, 25, 64, 65, 65, 72, 73, 73, 80, 80, 88, 88]
def r2sG : List Nat := [66, 67, 26, 74, 27, 75, 81, 26, 82, 27, 83, 26, 27, 89, 66, 67, 81, 74, 75, 89, 81, 82, 89, 90]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [80312018213442, 27536265396762, 80346139476561]
def xsM : List Nat := roots_91.map (· &&& dom_91)
def goalM : Nat := goal_91 &&& dom_91
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x7083f37a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0000000000000f0f0000f000f00000000000f000f00c0c0c0c000000000c0c0c0ca0a0a0a000000000a0a0a0af0f0f0f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 92 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf03fc0ce383c0007bf0db672ffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf93fd4ce3abca6dfbf5db672ffe56b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_91 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_91 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccccccccccc0000000000000000cccccccccccccccc, 62), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_91 == dom_91) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_91 goalM u ys) : RunD dom_91 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_91 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_91 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_91 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_91 roots_91 goal_91 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_91 goal_91 := by
    have h0 : isConstB dom_91 goal_91 = false := by decide +kernel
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

end S_91

theorem low_91 : Lower dom_91 roots_91 goal_91 6 := S_91.noCircuit

theorem low_115 : Lower dom_115 roots_115 goal_115 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc000c000c000c000c000c000c000c, 64, 66)] (by decide +kernel) (by decide +kernel) low_113

theorem low_117 : Lower dom_117 roots_117 goal_117 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x300030003000300030003000300030, 65, 69)] (by decide +kernel) (by decide +kernel) low_113

namespace S_95
def pairsG : List (Nat × Nat) := [(2, 66), (3, 67), (4, 12), (5, 13), (5, 69), (6, 14), (6, 70), (7, 15), (7, 71), (8, 12), (9, 13), (10, 14), (10, 26), (10, 74), (11, 15), (11, 27), (11, 75), (17, 81), (18, 26), (18, 82), (19, 27), (19, 83), (20, 28), (21, 29), (21, 85), (22, 30), (22, 86), (23, 31), (23, 87), (24, 26), (24, 28), (25, 27), (25, 29), (25, 89), (64, 66), (65, 67), (65, 69), (65, 81), (68, 69), (68, 70), (68, 76), (72, 74), (72, 76), (73, 75), (73, 77), (73, 89), (80, 81), (80, 82), (84, 85), (84, 86), (84, 92), (88, 89), (88, 90), (88, 92)]
def r1sG : List Nat := [2, 3, 4, 5, 5, 6, 6, 7, 7, 8, 9, 10, 10, 10, 11, 11, 11, 17, 18, 18, 19, 19, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 25, 64, 65, 65, 65, 68, 68, 68, 72, 72, 73, 73, 73, 80, 80, 84, 84, 84, 88, 88, 88]
def r2sG : List Nat := [66, 67, 12, 13, 69, 14, 70, 15, 71, 12, 13, 14, 26, 74, 15, 27, 75, 81, 26, 82, 27, 83, 28, 29, 85, 30, 86, 31, 87, 26, 28, 27, 29, 89, 66, 67, 69, 81, 69, 70, 76, 74, 76, 75, 77, 89, 81, 82, 85, 86, 92, 89, 90, 92]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [27536265396762, 80363557817413, 27587988556826, 80363319345745, 92453887234370]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 5 => 1
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xdadd1014
  | 6, 0 => 0xfe90c564b6d73b30981c673a83d52acc755dd7702c88a32208bdcc87
  | 7, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xeeeeeeee00000000eeeeeeeeffffffff0000000000000000aaaaaaaa0000000000000000ffff000000000000ffff0000ff00ff0000000000ff00ff00f0f0f0f000000000f0f0f0f0cccccccc00000000cccccccceeeeeeee0000000000000000
  | 0, 1 => 0x3333333300000000333333330000ffff000000000000ffff5555555500000000555555550000000000000000ffffffffaaaaaaaa00000000aaaaaaaa00ff00ff0000000000ff00ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x4329d663219c664321b66a432196421986643271664321656
  | 7, 0, 0 => 0x4321966
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe0ee7efff7efffffc0000000000e0e000000003fc003fffe0000e0f80f8007f800701c01fc001fc00000078f7e78c0383800000000
  | 0, 1 => 0xffffff8708187003ffc0001ffffff1f119930e99400003ffffffff00e0ee66cf16687c1fc1ffe01ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6febfefefff7efffffe152b215325e1e8448c044bfe023fffe9000f0fc0fab57fab2715d15fc04ffc4a2a32f8f7e78dbfafe152b2153
  | 0, 1 => 0xb5d5cd0708187001fdc00016fffda1e119930e99400001ead4deac25e1ee66cf16683c0fc152a0153
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 14 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 14 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 14 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 14 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xdc0183aa3123386e2045feb6
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_91 roots_91 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_91 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z6 : ∀ i, 0 ≤ i → i < 7 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 0 = true)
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
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_95 goal_95 := by
    have h0 : isConstB dom_95 goal_95 = false := by decide +kernel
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

end S_95

theorem low_95 : Lower dom_95 roots_95 goal_95 8 := S_95.noCircuit

theorem low_119 : Lower dom_119 roots_119 goal_119 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc00cc00cc00cc00cc00cc00cc, 64, 66)] (by decide +kernel) (by decide +kernel) low_117

namespace S_123
def pairsG : List (Nat × Nat) := [(2, 66), (3, 67), (10, 26), (10, 74), (11, 27), (11, 75), (16, 48), (17, 49), (17, 81), (18, 26), (18, 50), (18, 82), (19, 27), (19, 51), (19, 83), (24, 26), (24, 56), (25, 27), (25, 57), (25, 89), (32, 48), (32, 96), (33, 49), (33, 97), (34, 50), (34, 98), (35, 51), (35, 99), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (64, 66), (64, 96), (65, 67), (65, 81), (65, 97), (72, 74), (72, 104), (73, 75), (73, 89), (73, 105), (80, 81), (80, 82), (80, 112), (88, 89), (88, 90), (88, 120)]
def r1sG : List Nat := [2, 3, 10, 10, 11, 11, 16, 17, 17, 18, 18, 18, 19, 19, 19, 24, 24, 25, 25, 25, 32, 32, 33, 33, 34, 34, 35, 35, 40, 40, 41, 41, 42, 42, 43, 43, 64, 64, 65, 65, 65, 72, 72, 73, 73, 73, 80, 80, 80, 88, 88, 88]
def r2sG : List Nat := [66, 67, 26, 74, 27, 75, 48, 49, 81, 26, 50, 82, 27, 51, 83, 26, 56, 27, 57, 89, 48, 96, 49, 97, 50, 98, 51, 99, 56, 104, 57, 105, 58, 106, 59, 107, 66, 96, 67, 81, 97, 74, 104, 75, 89, 105, 81, 82, 112, 89, 90, 120]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [45188580991024, 80449457166914, 80449355526240, 27673704350234, 80346377951810, 96938642985264, 38565741946928, 80346678964305]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xdf0605d7d717d1f4cd1a0691b25c85777dacd9be3536a42f
  | 7, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f000f000f000f000f000f000f005050505050505050505050505050505f0f0f0f000000000f0f0f0f00000000f0f00000f0f00000f0f00000f0f0000f0f0f0f0f0f0f0f0f000f000f000f00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ca0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f0f0f0f0f0000000000000000
  | 0, 1 => 0xa0a0a0a0a0a0a0a00000000000000000000000000000000f0f0f0f0f0f0f0f0000f0f00000f0f00000f0f00000f0fa0a00000a0a00000a0a00000a0a0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x54720b6a5472165721906547280654726065432106
  | 7, 0, 0 => 0x5472106
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe3e0ff00f803cfc63333318e4d0000ffff00000fc000000fffc0ffffff00f803c0000f0f007e3f039ccccce71b2ffff000000000
  | 0, 1 => 0x39c0000000000000fffffffff03ffffff0003f00000000e7180
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe3e0ff00f923cd863333318e4d9252ffff524c0fd085555fffd4ffffffaafdb3f48a5f0f02fe3f279ccccce71b2ffffaaaa8492b
  | 0, 1 => 0x279c888884122000055557b6d402f7aaaa0002b25084444e7190
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 12 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 12 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 12 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 12 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 1
  | 6 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x50e3143c
  | 6, 0 => 0xe8ecd955c4577be392263c09739f5dad60d528e8599af9dd569c0c2d5213c5d141e4e9c020203355
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x925a4
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_113 roots_113 5 s ws hint
  | 1 => checkCutEntry dom_115 roots_115 6 s ws hint
  | 2 => checkCutEntry dom_91 roots_91 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_113 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_91 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 6 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 0 = true)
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 8 := by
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

theorem low_123 : Lower dom_123 roots_123 goal_123 8 := S_123.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(4, 12), (5, 13), (5, 69), (8, 12), (9, 13), (16, 48), (17, 49), (17, 81), (20, 28), (20, 52), (21, 29), (21, 53), (21, 85), (24, 28), (24, 56), (25, 29), (25, 57), (25, 89), (32, 48), (32, 96), (33, 49), (33, 97), (36, 44), (36, 52), (36, 100), (37, 45), (37, 53), (37, 101), (40, 44), (40, 56), (40, 104), (41, 45), (41, 57), (41, 105), (64, 96), (65, 69), (65, 81), (65, 97), (68, 69), (68, 76), (68, 100), (72, 76), (72, 104), (73, 77), (73, 89), (73, 105), (80, 81), (80, 112), (84, 85), (84, 92), (84, 116), (88, 89), (88, 92), (88, 120)]
def r1sG : List Nat := [4, 5, 5, 8, 9, 16, 17, 17, 20, 20, 21, 21, 21, 24, 24, 25, 25, 25, 32, 32, 33, 33, 36, 36, 36, 37, 37, 37, 40, 40, 40, 41, 41, 41, 64, 65, 65, 65, 68, 68, 68, 72, 72, 73, 73, 73, 80, 80, 84, 84, 84, 88, 88, 88]
def r2sG : List Nat := [12, 13, 69, 12, 13, 48, 49, 81, 28, 52, 29, 53, 85, 28, 56, 29, 57, 89, 48, 96, 49, 97, 44, 52, 100, 45, 53, 101, 44, 56, 104, 45, 57, 105, 96, 69, 81, 97, 69, 76, 100, 76, 104, 77, 89, 105, 81, 112, 85, 92, 116, 89, 92, 120]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [45188580991024, 80354967882821, 92518247379040, 39944426967344, 80423956778053]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 1
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x61ae21e0
  | 6, 0 => 0xd61221bdce189fc0ab927ca77330ab095c549113328aca9e
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x888888888888888800000000000000011111111111111111111111111111111cccccccccccccccc00000000000000033333333000000003333333300000000cccc0000cccc0000cccc0000cccc00033003300330033003300330033003300c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c33333333222222220000000000000000
  | 0, 1 => 0x333300003333000033330000333300000000cccccccc00000000cccccccc00000000000000033333333333333338888888888888888888888888888888b3333333222222223333333322222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x4219c563219b56a432196843215643215764321656
  | 7, 0, 0 => 0x4321956
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe0e000000003fc7c471cc6329fffff00000000000003fffc0000ff0000000fff8383e03f003e0181c07003f007c1c0383800000000
  | 0, 1 => 0x3ffffffc001ffffff0000ffffc00003ffffffff00e0ee38ce73580383bffff9cd6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x25e1e8208842136878471cc6329fffff924a842124a527fffd4a60ff4044925fff83a3e83f243e51b5c2f227f02fc7edfd7e492a1084
  | 0, 1 => 0x2feedb68001f6d6b60000ad67c00001b6d5ef7b25e1ee38ce735adfd7fffffdef6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 13 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 13 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 13 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xd89473b4c3e03a508b63455073bf584e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x1
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_117 roots_117 6 s ws hint
  | 1 => checkCutEntry dom_113 roots_113 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_113 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) := h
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
private theorem z6 : ∀ i, 0 ≤ i → i < 6 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 0 = true)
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

namespace S_126
def pairsG : List (Nat × Nat) := [(2, 66), (4, 12), (6, 14), (6, 70), (8, 12), (10, 14), (10, 26), (10, 74), (16, 48), (18, 26), (18, 50), (18, 82), (20, 28), (20, 52), (22, 30), (22, 54), (22, 86), (24, 26), (24, 28), (24, 56), (32, 48), (32, 96), (34, 50), (34, 98), (36, 44), (36, 52), (36, 100), (38, 46), (38, 54), (38, 102), (40, 44), (40, 56), (40, 104), (42, 46), (42, 58), (42, 106), (64, 66), (64, 96), (68, 70), (68, 76), (68, 100), (72, 74), (72, 76), (72, 104), (80, 82), (80, 112), (84, 86), (84, 92), (84, 116), (88, 90), (88, 92), (88, 120)]
def r1sG : List Nat := [2, 4, 6, 6, 8, 10, 10, 10, 16, 18, 18, 18, 20, 20, 22, 22, 22, 24, 24, 24, 32, 32, 34, 34, 36, 36, 36, 38, 38, 38, 40, 40, 40, 42, 42, 42, 64, 64, 68, 68, 68, 72, 72, 72, 80, 80, 84, 84, 84, 88, 88, 88]
def r2sG : List Nat := [66, 12, 14, 70, 12, 14, 26, 74, 48, 26, 50, 82, 28, 52, 30, 54, 86, 26, 28, 56, 48, 96, 50, 98, 44, 52, 100, 46, 54, 102, 44, 56, 104, 46, 58, 106, 66, 96, 70, 76, 100, 74, 76, 104, 82, 112, 86, 92, 116, 90, 92, 120]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [46274618330138, 92522558926944]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2aaaaaaa800000002aaaaaaa8000000055550000555500005555000055550000aa00aa00aa00aa00aa00aa00aa00aa0141414141414141414141414141414142222222222222222222222222222222255555555555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffff00000ff000000fff00e0e0fc00e00f01c1c03f01f00e0000e38c1ceedffff000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x9292ffff8a500ff004925fff40e8e8fc90e52f65c5c27f05f03e2525e38c3ceedffff924a10889
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_126 == dom_126) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_126 goal_126 := by
    have h0 : isConstB dom_126 goal_126 = false := by decide +kernel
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

end S_126

theorem low_126 : Lower dom_126 roots_126 goal_126 7 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(2, 66), (3, 67), (4, 12), (5, 13), (5, 69), (6, 14), (6, 70), (7, 15), (7, 71), (8, 12), (9, 13), (10, 14), (10, 26), (10, 74), (11, 15), (11, 27), (11, 75), (16, 48), (17, 49), (17, 81), (18, 26), (18, 50), (18, 82), (19, 27), (19, 51), (19, 83), (20, 28), (20, 52), (21, 29), (21, 53), (21, 85), (22, 30), (22, 54), (22, 86), (23, 31), (23, 55), (23, 87), (24, 26), (24, 28), (24, 56), (25, 27), (25, 29), (25, 57), (25, 89), (32, 48), (32, 96), (33, 49), (33, 97), (34, 50), (34, 98), (35, 51), (35, 99), (36, 44), (36, 52), (36, 100), (37, 45), (37, 53), (37, 101), (38, 46), (38, 54), (38, 102), (39, 47), (39, 55), (39, 103), (40, 44), (40, 56), (40, 104), (41, 45), (41, 57), (41, 105), (42, 46), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (64, 66), (64, 96), (65, 67), (65, 69), (65, 81), (65, 97), (68, 69), (68, 70), (68, 76), (68, 100), (72, 74), (72, 76), (72, 104), (73, 75), (73, 77), (73, 89), (73, 105), (80, 81), (80, 82), (80, 112), (84, 85), (84, 86), (84, 92), (84, 116), (88, 89), (88, 90), (88, 92), (88, 120)]
def r1sG : List Nat := [2, 3, 4, 5, 5, 6, 6, 7, 7, 8, 9, 10, 10, 10, 11, 11, 11, 16, 17, 17, 18, 18, 18, 19, 19, 19, 20, 20, 21, 21, 21, 22, 22, 22, 23, 23, 23, 24, 24, 24, 25, 25, 25, 25, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 36, 37, 37, 37, 38, 38, 38, 39, 39, 39, 40, 40, 40, 41, 41, 41, 42, 42, 42, 43, 43, 43, 64, 64, 65, 65, 65, 65, 68, 68, 68, 68, 72, 72, 72, 73, 73, 73, 73, 80, 80, 80, 84, 84, 84, 84, 88, 88, 88, 88]
def r2sG : List Nat := [66, 67, 12, 13, 69, 14, 70, 15, 71, 12, 13, 14, 26, 74, 15, 27, 75, 48, 49, 81, 26, 50, 82, 27, 51, 83, 28, 52, 29, 53, 85, 30, 54, 86, 31, 55, 87, 26, 28, 56, 27, 29, 57, 89, 48, 96, 49, 97, 50, 98, 51, 99, 44, 52, 100, 45, 53, 101, 46, 54, 102, 47, 55, 103, 44, 56, 104, 45, 57, 105, 46, 58, 106, 47, 59, 107, 66, 96, 67, 69, 81, 97, 69, 70, 76, 100, 74, 76, 104, 75, 77, 89, 105, 81, 82, 112, 85, 86, 92, 116, 89, 90, 92, 120]
def mpG : Nat := 0xffffffffffffffffffffffffff
def pool6G : List Nat := [47378441834010, 92673991052357, 80312018213442, 92526870671460, 27587989609498, 96938642985264, 92453887234370, 80363856216657, 27673704876570, 80363557820994, 46274635173146, 80432242962529, 80363791724625, 42980968327216, 80432242765921]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 1
  | 6 => 68
  | 7 => 578
  | 8 => 574
  | 9 => 43
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xcc68dc58
  | 6, 0 => 0xf62a03f6f5d78a13f5080049f2d8b0c5f0d8a18def5bf7a4ee1380c6ecc0a529ec74303fe7ad4451e704dad0e56cd048e1f225fcdb94e68edb92f95ad519d600bf5600d8bb115f05b96108cfb5f9d5f3b22f2414b153d689b1326566ae633b36acea3d17ac7269deabcdcecaaa44f538a8bade5ba2dd94fc9f325e899f04d6289d8f27a09949b7d38d17f9e28b72df238649b84d860bbdd5813635667f2d479a7b1491c279c8bbde70d5c6947052ea256af9f9c5672581406227320658788b5a56e712f65689f060561dda45512bf4a14f0994e346e00daa446f8bb93dedfaa337ddd8cd3701c37130d6b87e2255d1eb1e3bff6e0ddb4fee085b331c02af00bf
  | 6, 1 => 0xfed3f6a6fc91504efc51c887f680fe68
  | 7, 0 => 0x1abab82519f11f49193520121919e216190d62d61885cd54185335d217f3691517e3a58a17ac9467178158301779615f1773c5cd16fee696166030cc15c96317158ea45c152e337513db80c4135e157513525e1412aa55281217d218120d0f3e116886d5110bc7f0107ee145101631ce0f0ab8f50e262e370e150fb00d943bdc0c22cb6f0bfe21200b4e36c20ae790840ac3c2f00a9cbbfd0a6e173a0a67eaaf0a48896a0a4627ff0a35e04f09f6888909ecdd2d09e905690969881f08ff05a50891d3ec087b508f08439c0e07afb53306e6a5af06a874ac064b521604e2684b046ae0e103b4ae7b02ed7fe9029be8b60217f6ea00ee7a9a00ed565700173993
  | 7, 1 => 0x3cabcc2d3b8dcaae3b6da7023b0cf8683af7f12a3acedbae3aafa0d53a12801f39810fb63927368d375409f436ae23583652973f36269e4a35d2ac593504a780347febe233153461328181fc30c1874830390d822f3605002ea2529b2e2d98992cc663a72b6264c42adb17f52ad8a0572aaf75172a65c2f42a0ba29a29c92c4f28e7344628727a44283e1289279c0d672792ed33278b7ca5274327e3272ca486251ff9a024100aab23daaaca23b1ff2e21e86689218e6eda2113d1dc20d44a15208cfc2520144bdb1fc888ca1fb278471faa8cc91e4bb9171e40eba91daf3f791d689b691d04ddf91d01ac191caf01861cadccc41c1b4f211c0f84c21b4ae329
  | 7, 2 => 0x593190ac58ca27a658bd71e35821f3d6577cac46577b60b057589504571f670657070c4f56b5173b560b0546556ef3b354b18e325442c47553b74a9a52f0f793529eb812528bda6c5263eb31523ac7af5066d3f14fe2b4ad4f6d14b64f3dc68f4ee0a3f94ec637de4deb255e4dce60824d7ce0cc4d5727714cdeec904ca8ccdc4bec6c984a77870c498c6bec490b198948eba98648d1af4748471d16467018b6446036eb4417dafc436df6ca434e2aa443258224428bfec1409dd7e74073459e406ff8b6406abf2a406732c9400dc2563f8ec7693f4904683ec585cf3ea2494b3e60d2653e43a00d3df1af803da1925e3d6d90453cf23fa03cd70c963cc63f52
  | 7, 3 => 0x708c04e0705bd5bb70570559703d20ac6ff9f4c36e93a4626de78ef06d1e52536bc2002f6b7f01cc6b12ba756a5d6d8d68f20d4768cef00368c9207468afb55268a99dbe687bc9d3682b067e6810395f6788e50e66e9484066b815de66028f3c65f834e665e3813165a3f96a6546d6d46482279c6351347a630a18df6309a56b62d1bbfe6200f11861b207b26137a5486115383f6107235260fcf78960ac542c60910ee560641f3f602862dc601628c45fd6473d5fb2d2c55f9f1b625f1c13215ef28c9d5ec709475e0501665ddd122b5d557ca95cab9ecd5bf685265b7021465b5bdba75ae63bb05a8ea3bb5a3f1ea55a25d20559fde2ca59a76ea1598673b5
  | 7, 4 => 0x8d32f1478d321c798ce6217b8cadea3e8b9bc9e58aa9e6148a8a0eb689250e10883da61f8822531b880cee8687ef607b875bae1686a6bff6859514ce84f4cfc8845e76be84219e8283bdb7d783337b9383134f6282c7909582afd579828287ca82649a208255a15a81cfd0f981c1eef5806b993a8022a2eb7f570ff07f363b107f0fd0997ea358697e44617c7cff4c067caee35a7ca54b707c8e66227c23b9497c09507f7c06d0a07bdf6dff7bd4fcb57b6994847b2d98fc7b2246947b0c71ee7a08e9ba79f31e1878af36c178adaf3c78975718785591a877f5cd5476f25705768628ac7678ce5c76689af47567283f754e146e73a2ad4571e3825270abd6ca
  | 7, 5 => 0xaa5056b2a9f54c86a8bade5ba833ebf6a8069e47a73e3472a6a46309a681b707a5efafb7a5bf1129a5b5f8c4a56f79faa544fc09a4cde5cda4c961ffa491b5e1a3596970a2d4b0bba2836283a26cdf26a21406eba1c4a359a17419bfa16164ffa0c698b2a08d7b9ca05b11eda000a43a9f73db939f7181e09ef5815a9ed2da6d9e0341399d46d0fb9d1992669ce38a169ccf51649c6c5b109c00885b9bc9c8119b92527f9b02a3d69a588ae199e7c589993a63059886f9ef988194bd984822e4979656a2975b89c195faf2c595ec23b494e1faa094d56bb3948e1dc39329b4689311c7ee9254013c91a06b6c919a97cf912a35408f4736618da15e9c8d43f40c
  | 7, 6 => 0xc27ba007c21f11bec1d8c557c18604b2c17e92afc0e461f9c07bc497c03196abc02b1d27bfdc2143bf2f091cbf0d2c90beeeeb2fbed8990fbea16afebdcc3961bda6d551bd920a2cbd7d5e91bd67066dbc9c0c5fbbc3745abb4aa2d8bace1b3bba2102eeb9b17a84b91d7abab8e1ccfeb8adcae5b89a4bd5b8327a40b739b4d9b678c9cab5f12616b5e996d6b57b861fb55bb435b54488cab5371cfab48743cdb4581ccab3dfc361b2df2d80b2b73e45b2706275b23aac22b20a6775b03607c1b02dfc91b00631f0aff06557afb0dd90af7c2f46af78afc3adf88a58adc1bc9cadc0bf04ac9d4b7eac82173dac5bd2c7ac52b293ac52b204ac132a3dab192b4b
  | 7, 7 => 0xdc2eb288dc185a64db80ec10da5c4dc1da208f12d9ec8cf9d9b38a9fd9a51b08d9653f2fd9541a87d7b888aed7b762f6d7835ce7d74b9fccd723b091d6c89731d66a4724d57f5945d545c405d528abd2d4c61c2dd4a27a0dd46a395dd42cda16d40d082cd3e9fcb3d39c51fed3984e2ad28a48fcd202a09cd168923cd0f9b3c2d0af28cfd045cd86cfee0827cfb91ec9cf007eb0ce503d92cd3d5fe9cd203388ccf20270cc88d239cc669e25cbaf31f0cb37e1d1cb214f4fcb0b16d7c945605bc81f2730c763ea74c72e71cbc6f5f05bc69f804ec5eadf37c57678aac56630fac5330afec4cca68cc4c30ea2c49e94e4c45af3f8c3aba13ac38757b6c3246cf4
  | 7, 8 => 0xff68985bfe73b633fd9c6aa0fd3b8b21fd022995fc09642efb9fd784fb9b0fd5fb763187fa06cc4ff93ef24ef89ee462f7cea0c2f7aedcd5f79672f5f78595cbf780c77cf7470b40f6be1b59f64e45d9f51b9b1bf4fa931af4e803e7f4a87c20f44badfaf430ed6ff2240d46f0dc5a1ff0d8a18df0b3f493f0af8180efd50b66eed4678eeeceda20edb1d2a7eca9b022ec9750c9eb6b3dcfe9d2a346e95de944e91572e0e878d51fe81b4a50e6af0601e6311454e5fd3d0de5d574bbe5d3c32de5abbc3ae550d445e4205b86e293de15e13c0a65e0f8803fe08fee79e075f5ffe02fe6a6df7e4a35de50faa1dda632d3dd89ed06dd749ccbdd1950dedd17d239
  | 7, 9 => 0xffed5e5cffdf9f6a
  | 8, 0 => 0x1ab0bdc01a8a871e1a69146e19cec22119adf713191da05119056fde18f6971718d249fc18734bb3179e92531783eafc155b231b13e066d313e03d4013b9b2991398ef5013525e1413172ba7127e0843120d0f3e12034bf411afeca811aa665d1147512f1134d98b10cf47f710ac64741088948f100673930fd78a7a0fc3b1df0f5129f60f3ad1d20f0eb80d0d7d6c860d3268a60c773f860abeb7b10a7c280e0a7b81a90a79ceff0a6e173a0a4627ff0a2c15650a1fa6d608f35af207c4f17b074f5184072f7f9a06f85203069910f806313f63048b09aa0335e21d030b9f2e02c61e3b02b2e7c0029f3d0301dbcf080163536b00ddf2a300cfb35b00672439
  | 8, 1 => 0x340a2dc333fa8a6f3380ffa7331bd8e2330fd5ca3271372f326090e2321af59831e4c1ee316461b031604e143158e5f72efb36e42eeb9d9e2ee480802ecb0af82ecb07db2e8161812de250752d137bb42c82af0a2c05ae5b2b78e66d2b7606152b61d0852b1fd4852adb030f2a92cbe42a4383fa2a23fcd82a134ad92a03bd0c299e18fb292cd5a028f77bf628e43b1e28d33cda283e12892770017727335ae826e769e82629e4ba25eb3ab625cf8ed2258b0893254a64ef25050bbd24582c8422cbe4a522643afd224ab559211ed87820d53b2f20d44a151f62a8161f598dcd1ebe6d631d6cc1251d6b14241cf51ab41cca14431bfa5e071b7a5e6c1afe2ed5
  | 8, 2 => 0x5146eedb4fd860234fb656414f3dc68f4f23b3f54ef8d9b44ed5f4fa4ea4dd984ddd2f934d5b0f1f4d2c78994c197ce34beff0934bda97b44b8bd0864982a83a48812873485d335648262bfc47aa86504747e7a84729fcca466ebc01460f732745f2116545c4a49d454ab35b451b37f944e8ce4a44a1f9124464ac9d426ce2424210a9cf41bedf38416b83fa41579f7d4129e34b40bb73743fb6052e3fa2db913f3c68383ea9d6383e8e344a3e70b6583d0801793c47a3c83bef7fd43b6203c23b20111c3ac240543ab9038338b59803386f3fd63804dfb9379bce5137839df33758d8c1360eea82357b3705351f4ba5351f28e734a6bbf3348ca9593415ef49
  | 8, 3 => 0x6c2af9786ba28d866aad1ab56aa6156169a020e968cac9576820446d67c38335670c27f966d67f9366a00faf6684927766337e2b65c297b665a3f96a632cf89862df2e226256236e6252acaa61c4ca0960de9ed75fe8db155fdbcaf95ed814615ec4e5225e76f40d5e46c38d5e10b92b5df356535dd1ec855d220a4f5cf92bd15c19f3645c09abb45b9300ff5b104e755aa362225a659f515a4f1bf45a3189ca5a2ad2705a10bfd658afec95587c401157f54dac56dcfc7456cab36256bc14ea5648323b555817c9548865cf547a381d546fb41b5464510053af9a6d53a138d5536d36bc52f4ce4052c7434052979231528823fa5287781551e8ca485193eedc
  | 8, 4 => 0x855fe17684833e2e84554d618379858d82912c5381a0fddb815e91d780bf2f2980761e008059a252800163fe7f3218677ee8f9c37e439ce07e29b6107e22d36f7dbe67387cd1c3137caee35a7be224367be06ce07ba151157b71e4607b6994847b4f81ea7b0689127b0410d47a915ed17a72d5957a4a86af79eed83c79eac4a479e8677d7824a817781bbe8877a9b5ef77180559770394487656ba3b75ae762f75a33844756a51b37433b9e774202eff73f2d57473d65445739aba4d733d97b772b08f16712eded370c409cc709007b3702538917014b70e6ff842d26fe72bac6efb5b9c6e99fac66def1a866ddf9bf86ddf391b6db13d6a6d097f346c3fb0cc
  | 8, 5 => 0xa2856c09a22ad984a1893cd7a1227608a11191f4a09a0343a08a9f8fa01ea3699fdffdca9f7083209ee876949e3da5289d5b548d9d4346a79cc887c49c8471599c702a6a9b2729919a1ae87b99f35381999d40fd9980045f98a02c339856c76d97c1956c97a08bf0973ed5bb971b78fa9676bde995a94f0e9501a085948b205493ef512a923e8a8f92271bc392251e76916cbbed913ca0a890f3b9b09089b001904481bd9016997d8f7e85b78e158a828d8d8c8c8d6196138d3fc2168cf5db518bfe1f158bf9ac1f8b46ae338af104c38abc432d8a59084f8a31c0758a2e6d01891d8b73887fc317887d9a7e878f7c00873abcfc869920c38679d8ee863e8dca
  | 8, 6 => 0xc1a17268c0b1d38bc05ae385c01f313fbe91cc00be3cff8dbda79e73bd248dbdbceb6dddbc61b383bbe65413ba7e2584ba5dd02cba193071ba09eb20b917cd8fb8a6039ab893fc46b88be143b7f3667ab7b74c96b777c4cfb6e81122b655f301b64c94f2b54ee1f2b5416367b4e46663b2eae545b2de2e72b2c3d893b2aee19fb1b9b89cb1969067afe6373aafb0dd90afb0ccd5af29480eaf1936ebae97cbcaad512624ad3efc7bac857047ac0707d9ac03c689abd1ae2fabb93d63aba938e9aba72f48aaab0016aa2928b5a9167427a8fc6209a8836763a854886da8249728a7d6ccb2a7325707a69ea38aa46d1040a437b696a3bc95ada2dc573ea2bcd0bb
  | 8, 7 => 0xdf7e4a35df752a01df632782df333469deea97d0ded08536dec9a6b6dd999779dd2676c2db9cc1d4db1f1e4fda117184d9997548d92f797bd909a4cbd8bf007fd86244efd76b586dd7575791d744e4e4d702bf77d6324223d6069045d54d50f2d4e71ac7d4029aa7d395ba5ad3261dd9d303e22ad2ef6187d2e7ae7fd292fa8ed1273473cf7e006acf56029bce077de0cdf784aecd8669b3cd75390ecd6a2309cd3d5fe9cd1adb1fccf611f9cbc2a3a1cb9ed109cacc134fcaada87dcaa8a944ca6f605dca247a61c749d4ecc6ac745fc5b466f5c5abd254c57678aac4c3a943c401c7bcc3fbbc62c35c2706c31a71ffc25b793ec2054b3fc1c961a3c1c7c6d9
  | 8, 8 => 0xff958801ff26a433fea82cddfe1aa226fe02d276fd6c77f0fcfd74c7fc959272fc53be82fbd7cab9fbb7c077fb443382faea3f8cfa3b72c5f886cad6f855826cf7e6fda7f7705476f6b1a46cf5d284e5f52ca743f4ea3e47f4a87c20f2d80fa1f2d2750bf284aa95f2721ab8f16dda4df1551f9cf0fa02bdf0c94cbff062e301efd70c9eef602a22ef463ff4eef0d408ee5c5056ee43f5cfed235708ec02065ceb6e52dfeb387d72e9ece1f0e955a311e92f5526e7b46f4be7a23e5ee79942e3e646e807e548998ee5443967e5439b84e4ee52bee3e7eb29e3db6be9e2b31bb3e28d7487e0ad28e6e052c65fdffc3c88dff6d8e6df995cf2
  | 9, 0 => 0xf4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cbc2a3a1c56e85b2be137c31b777c4cfb398956eabfe9dd5aa83b7faa31aba40a11191f4904481bd867a875885e9baae7be7163e6aa6156163e0daa35c4f4d0e5c19f364586cdc5d4d8b8bdc4328eb013dd5d1c13d421e4436c21e2331caa44b30be63352efa42272a92cbe415d5932113753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff06b831c8
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfffffffffcfcfcfcfffffffffcfcfcfcffffffff00000000ffffffff00000000ffffffffccccccccffffffffccccccccffff0000ffff0000ffff0000ffff0000ffff0000eeee0000ffff000000000000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffeeeeeeee0000000000000000
  | 0, 1 => 0xffffff00ffffff00ffffff00ffffff00ffff0000ff000000ffff0000ff000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeeeeeeeee00000000fffff0f0fffff0f0fffff0f0fffff0f0fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffffffffffffff0000000000000000eeeeeeeeeeeeeeee0000000000000000
  | 0, 2 => 0xff00ff00ff00ff00ff00ff00ff00ff0000000011111111ffffffffffffffffffffffff22222222ffffffff22222222ffff0000ffff00000000ffff0000ffffccccccccccccccccccccccccccccccccaa55aa55aa55aa55aa55aa55aa55aa550000000000000000ffffffffffffffffffffffffccccccccffffffffcc00cc00
  | 0, 3 => 0xffffffffffeeffeeff00ff00ff00ff00ffffffff55555555ffffffff000000000000ffff0000ffff0000ffff0000ffff00000000333333330000000033333333ffffffffaaaaaaaaffffffffaa00aa000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0feeeee0e0eeeee0e0eeeee0e0eeeee0e0000000005555555500000000ffffffff
  | 0, 4 => 0xffffffffff00ff00ffffffffff00ff00ffffffffccccccccff00ff00cc00cc00ffffffffccccccccffff0000cccc0000ffffffff00000000ffff000000000000ffeeffeeffeeffeeff00ff00ff00ff00ffffffffffffffffffffffff00000000ffffffffffffffffffff0000ffff0000fc00fc00fc00fc00fc00fc00fc00fc00
  | 0, 5 => 0xffffffffcccccccc0000000000000000ffff0000eeee0000ffff0000eeee0000eeeeeeeeeeeeeeeee0e0e0e0e0e0e0e0ffffffffaaaaaaaaffffffff00000000aaaaaaaaaaaaaaaa5555555555555555ffffffffaaaaaaaaffffffffaaaaaaaaffffffffffff0000ffffffff00000000ffffffffffffccccffff0000ffff0000
  | 0, 6 => 0xff00ff00fc00fc00ff00ff00fc00fc00eeeeeeeeeeeeeeeeccccccccccccccccaaaaaaaaaaaaaaaaaa00aa00aa00aa00ffffffff11111111ffffffff11111111ffffffffeeeeeeeeffffffffccccccccff00ff00ff00ff0000ff00ff00ff00ffffffffffeeeeeeeeffffffff00000000aaaaaaaaaaaaaaaa0000000000000000
  | 0, 7 => 0xaaaa5555aaaa5555aaaa5555aaaa5555555555555555555555555555555555550000ffff0000ffffffff0000ffff0000ffff0000ffff0000ffff000000000000ffaaffaaffaaffaaff00ff00ff00ff00feaafeaafeaafeaafc00fc00fc00fc00ffff0000ffff0000ffff0000ff000000ff0000ffff0000ffff0000ffff0000ff
  | 0, 8 => 0xffffffff00000000ffffffff0000ffff00000000ffffffff00000000ffffffffcccccccccccccccccc00cc00cc00cc00eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffff0000ffff0000000000000000000011111111111111111111111111111111ffffffffeeeeeeeeffffffffeeeeeeeeaaaaaaaa88888888aaaaaaaa88888888
  | 0, 9 => 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0ffffffffffff0000ffffffffffff0000aaaaaaaaaaaaaaaaaaaa0000aaaa0000ffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00000000000000000033333333333333333333333333333333ffffeeeeffffeeeeffffeeeeffffeeeeeeee0000eeee0000eeee0000eeee0000
  | 0, 10 => 0xffffffff555555550000000000000000ff00f000ff00f000ff00f000ff00f000ffffffffffaaffaaff00ff00ff00ff000000000000ff00ff0000000000ff00ffffffaaaaffffaaaaffffaaaaffffaaaa0000000055555555ffffffffffffffff00000000555555550000000055555555ffffffffaaaaaaaaffffffffaaaa0000
  | 0, 11 => 0xff00ff0fff00ff0fff00ff0fff00ff0ff0a0f0a0f0a0f0a0f000f000f000f000f000f000f000f000ff00ff00ff00ff00ffffffffeeeeeeeeccccccccccccccccf0f0f0f0f0f0f0f0f000f000f000f000aaaaffaaaaaaffaaaaaaffaaaaaaffaaffffffffddddddddffffffffddddddddaaaaaaaaaaaaaaaaffffffffffffffff
  | 0, 12 => 0xdddddddddddddddd0000000000000000aaaaaaaaaaaaaaaaaaaaaaaa00000000cccccccccccccccccccc0000cccc0000eeeeeeeeeeeeeeeeee00ee00ee00ee00aaaaaaaaaaaaaaaa8888888888888888fffffffffffffffff0f0f0f0f0f0f0f0aaaa0000aaaa0000aaaa0000aaaa0000ffffffffffff00000000000000000000
  | 0, 13 => 0xaaaaaaaaaaaaaaaaffffffff0000ffffffffffff0000ffffffaaffaaffaaffaaffaaffaaffaaffaaaa00aa00aa00aa00aa00aa00aa00aa00ffff5555ffff5555ffff0000ffff000055555555555555550000000000000000aaaa0000aaaa0000ffff0000ffff0000ffffffff55555555ffffffff55555555
  | 0, 14 => 0xccccccccccccccccccccffffccccffffddddddddddddddddddddddddddddddddaaaaaaaaaaaaaaaa0000aaaa0000aaaa55555555555555555500550055005500ffffffffeeeeeeeeaaaaaaaaaaaaaaaa00005555000055550000555500005555000000000000000000ff00ff00ff00fffffff0f0fcfcf0f0fffff0f0fcfcf0f0
  | 0, 15 => 0x222222220000000022222222ffffffffaaaaaaaaffffffffa0a0a0a0ffffffffaaaaaaaaf0f0f0f0a0a0a0a0eeeeeeeeeeeeeeeeffffffffffffffffff000000ff000000ff000000ff000000ffffaaaaeeeeaaaaffffaaaaeeeeaaaa00ff00f000ff00f000ff00f000ff00f0ffffccccffffcccc0000000000000000
  | 1, 0 => 0xff00ff00aa00aa00ff00ff00aa00aa00ffffffffffccffccff00ff00ff00ff00ffffffffaaaaaaaaffffffffffffffff00000000000000005555555555555555aaaaaaaaaaaaaaaaaaffaaffaaffaaffffaaffaaffaaffaa0000000000000000ffff0000ffaa0000ffff0000ffaa000000000000ffffffff00000000ffff0000
  | 1, 1 => 0xeeeeeeeeeeeeeeeeeeee0000eeee0000ffff0000ffff0000ffff0000cccc0000aaaaafafaaaaafafaaaaafafaaaaafaf00000000111111110000000011111111eeeeeeeeeeeeeeeeeeeeeeeeccccccccffffffffffffffffaaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0ffffffffffaaffaaffffffffffaaffaa
  | 1, 2 => 0xffffffffaaaaaaaaffffffff8888888855555555555555554444444444444444ffff0000aaaa0000ffff0000aaaa0000fafafafafafafafafafafafafafafafaaaaaaaaaaaaaaaaaffffaaaaffffaaaaffffffffffffccccffffffffffffccccffff0000cccc0000ffff0000cccc0000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0
  | 1, 3 => 0xf0f0f0f0f0f0f0f0f000f000f000f0011111111111111110000000000000000aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccccccccccccccffccffccffccffff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0aff00ff00cc00cc00ff00ff00cc00cc00
  | 1, 4 => 0xffffffffff00ff000000000000000000fffffffff0f0f0f0fffffffff0f0f0f0ffffffffaaaaaaaaff00ff00aa00aa005555555555555555ffffffffffffffff3333333333333333330033003300330033333333333333333333000033330000ffaaffaaeeaaeeaaffaaffaaeeaaeeaaffffffffaaaaaaaacccccccc88888888
  | 1, 5 => 0xffffffffaaaaaaaa0000000000000000ffffccccffffccccffffccccffffccccccccccccddddddddccccccccddddddddffffffffffffffffff000000ff000000f0f0f0f0f0f0f0f0f0fff0fff0fff0fff0fff0f0f0fff0f0f0fff0f0f0fff0f0ffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000
  | 1, 6 => 0xffffffffffffffffffffffffaaaaaaaafffff0f0aaaaa0a0fffff0f0aaaaa0a000000000555555550000000000000000aaaaaaaaaaaaaaaaaaaaaaaa88888888eeeeececeeeeececeeeeececeeeeececffffffffff000000ffffffffff000000ffffffffffffffffffffffffcccccccc11111111111111113333333333333333
  | 1, 7 => 0xaaaa0000aaaa0000aaaa0000aaaaaaaaaaaaaaaaaaaaffaaffaaffaaffaaeeeeeeeeeeeeeeeeeeeecccceeeeccccffffccccffffccccccccccccccccccccffffffffaaaaa0a0ffffffffaaaaa0a055555555555555555050505050505050fffffffffcfcfcfcf0f0f0f0f0f0f0f0000000ff000000ff000000ff000000ff
  | 1, 8 => 0xeeeeeeeeeeeeeeeeecececececececec005500550055005500ff00ff00ff00ff1111111111111111fffffffffffffffffafafafafafafafaf0f0f0f0f0f0f0f0ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00ffffffffffffffffeeeeeeeeeeeeeeeeaaaaffffaaaaffffaaaaffffaaaaffff
  | 1, 9 => 0xffff0000ffffffffffffffffffffffffffffffffffffccccccccccccccccffffffffffffffffffffffffff00ff0055555555555555555555555500000000ffffffffaaaaaaaaffff0000aaaa0000ffffffffaa00aa00ffffffffaa00aa00aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb000000000000000000000000ffffffff
  | 1, 10 => 0xfffff0f0fffff0f0000000000000000000000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafafeeeeeeeeeeeeeeeeeecceecceecceeccaaaaaaaaaaaaaaaaaaaaaaaaffffffff55555050555550505555505055555050ffffffffffccffccffffffffffccffccf000f0f0f000f0f0f000f0f0f000f0f0
  | 1, 11 => 0xffff0000ffff000000000000000055555555555555555555000055550000f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5aaffaaffaaffaaff00ff00ff00ff00ff00550055005500550055005500550055ffffffffff00ff00ffffffff00000000ffffffffffffaaaaffffffffffffaaaaddddddddddddddddcccccccccccccccc
  | 1, 12 => 0xffccffccffccffccffccffccffccffcceeeecccceeeecccceeeecccceeeeccccffff0000ffff0000cccc0000cccc0000fff0fff0fff0fff0fff0fff0fff0fff0ffaaaaaaffaaaaaaffaaaaaaffaaaaaa00003333000033330000333300003333ffffaa00ffffaa00ffffaa00ffffaa00ffffffffffffffff0000ffff0000ffff
  | 1, 13 => 0xffaa0000ffaa0000ffaa0000ffaa0000ffffffff00000000ffffffffffffffffffffffaaffffffaaffffffaaffffffaaffffffffffffffffffffaaaaffffaaaaf0f0f0f0f0f0f0f0fffffffffffffffff0f0fffff0f0fffff0f0fffff0f0ffffffffffccffffffccffffffccffffffccccccccccccccccccffffffffffffffff
  | 1, 14 => 0xffffaaaaffffaaaa0000000000000000ffff0000ffff0000f0f00000f0f00000ffff0000ffff0000ff000000ff000000fffffffffff0fff0fffffffffff0fff000ff00ff00ff00ff0000000000000000ffeeffeeffeeffeeffeeffeeffeeffee00000f0f00000f0f00000f0f00000f0f00000000000000000f0f0f0f0f0f0f0f
  | 1, 15 => 0x333333333333333300aa00aa00aa00aa00aa00aa00aa00aaccccffffccccffffccccffffccccfffffffffffffffffffffffffffff0f0f0f005050505050505050505050505050505fefefefefefefefefefefefefefefefe000000000000ffff000000000000fffffffffffffffffffffafafafafafafafa
  | 2, 0 => 0xfffffffffffffffffcfcfcfcfcfcfcfcfafa0000fafa0000fafa0000fafa0000fffffffffafafafafffffffffafafafaffffff00ffffff000000000000000000ffffffffffffffffffaaffaaffaaffaafffffcfcfffffcfcfffffcfcfffffcfc00ff000000ff000000ff000000ff0000ffffff00ffffff00ff00ff00ff00ff00
  | 2, 1 => 0xffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffffaaaaffffaaaaffff0000ffff0000fafafafafafafafa0000000000000000ffffff00ffffff00ffff0000ffff0000fffffafafffffafafffffafafffffafaffffffffffffffffffffccccffffccccfafaf0f0fafaf0f0fafaf0f0fafaf0f0
  | 2, 2 => 0x55005500550055005500550055005500fffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000fffffffffffffffffffff0f0fffff0f0ffff0000ffff0000aaaa0000aaaa000055550000555500005555000055550000ffffffffffffffffaa00aa00aa00aa00fffffff0fffffff0fffffff0fffffff0
  | 2, 3 => 0xffffffffaaaa0000ffffffffaaaa0000ffffffffffffffffaaaa0000aaaa0000ffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0fffafffafffafffafffafffafffafffafffff0f0fffff0f0f0f0f0f0f0f0f0f0ffaaff00ffaaff00ffaaff00ffaaff00ffaaffaaffaaffaaaaaaaaaaaaaaaaaa
  | 2, 4 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xa040180802006
  | 6, 0, 0 => 0x1804010987400c000301004010e001800050d810040104b0000c040104c340060001808020506412c000281004010c025800050301002170030002c060200802136000142a040100412c00030080213068518000602004261204b000221002008020d6000141e0e0083412c000281004010602580c0b0200814090438000e060200802006
  | 6, 0, 1 => 0x5408020087012c000281808020d0018000516010021704b0000c0401004262b6000a852210100426c000b0140c040100580005110a0040106b0004e04130041a096000880825010041ac000209004010982180c210208c02130438000a2202008020060302c42200983412e0008008020d0e825800060207c02130030000a1e0200802096
  | 6, 0, 2 => 0x1468040100412c00198180802008bd8000602004260d1930000a3102008020960001462040100400c0003010040a0080180010020080209183000580401004262f6000185c020084c00c0003010040a168258000514884040106b0000a060207c020060001808020084c00c00088145804010058002c02008021c04b0000a06010043a006
  | 6, 0, 3 => 0x400802008f812c00030f404010983580005030b804010030000a211e008020d6000140c040100400c050302c082006825c000516010760104b0000c041d004260960001472020083412c00028b004010e825800061c004260d04b0140c0b020dc1a0970001458040106812c000301004011b0bd8001015010040104b0002004010046a096
  | 6, 0, 4 => 0x180401098fc12c0013814080200801800060200426170030000a2c02008022f6
  | 7, 0, 0 => 0x189801098343a4b70001802440985c3a097000b00c04010049409700018920200920260970011c08020084c1a097001040c020084c3a097001040c0401004380970001004011b04c8c0970308408200084c1a098000a80c04010048a0970001808020091026007000140c02068683a097000a80c2101004264370001808020500484097001040c040104c34097001040c040100480097
  | 7, 0, 1 => 0xb00c040084c2e097000184001098343a0970009c0a04008342e097000185c02009102609700018080209868a2097001400c040100426097000440c0401004263e700018084c2784c1a097000140c040100426007000180401098741230700018040d250683a09700044820503010040170001808010985c12087000180802008701230700138580401004260970001842020084c9a437
  | 7, 0, 2 => 0x180401099683a097000440c0401004943070001048020084c9a097001640a060200802097001600c0401004260970001808020084c125770001808560084c7c097000180401098343a097000a80c042a8042609700014080200834a809700018040109874a209700018a602009202609700014442102008020d7001480c04010042609700018260d0d05c3a097000440a060200802307
  | 7, 0, 3 => 0x1004010998c8c097000180802051888809700018a60209984340970001808020084c5e307000440c040084c2e307000440c0401110261a70001842020084c1a60700018085f0084c1a09700018083b2f04c12307000440c042e804260d7000cc0c0401004260970001808020097026097028181604010281a0980001808022784c123070001004131f0688c09700018045b098343a097
  | 7, 0, 4 => 0x180801099982e097001040a220200802097001600c690100426097000440c04010042608700018083b2f04c1a097000180802009147c097000440c0200910261d7001a00c0401004940970009c08020083438097000140c042b0041a0970001808020084c126770001842020084c7c43700018080200998940970000802131f0748c09700018080200994123070001808020099026097
  | 7, 0, 5 => 0x10040d250688c097000180802098d4340970001808020084c126a7000140c21010041a437000140c0436804d80970001048020084c7c097000109801098348c4b70001002440985c8c09700160220602008261a700018d6020084c126a7000440c0209834341d700014440401004123070004458060200802137001a00c040084c2e097000444e0502008020d7000440c040084c1a177
  | 7, 0, 6 => 0x18040109984e4097000184201098342e43700004260d0b8748c09700018080109834e24b7000140c70020081a097000184202008349443700008020d250748c097000180401098d43a09700010260d0d05c8c097001600c0401004266f700160220601004261d7000a40c2101004260d7000104001098348c09700040084c010041a09700014dc02008343a097000a80c04009282e097
  | 7, 0, 7 => 0x18080109834f2097000180401099343a0970001842020084c1a787000a80c041d80426097000180802009dc1a0970001808230084c1a0970001808023b04c340970001048020083494097000000a2c020080209600018040109874ea09700044d00602008021370001808020084ce8097000440c0401004266670001808020084ce60970001808020993434097000c40c040100426097
  | 7, 0, 8 => 0x1902020084c1a0970001804013b04c3a0970001004010983500097000140c0401004fe09700044540602008024a7001f80c040100426097000180802009f426097001f022060200802137000d00c040100426097000440c042b004260d7000104801098342e0970014c0401099848c0970003cf601098348c097000440802009102646700018f4040100426097000140c04008f82e097
  | 7, 0, 9 => 0x180801099082e097000440c04010048a0d70016022040100426467001040a0602008340970001808020084d08307000440c0436804266c7000440401098343a467000a80c0401004ca0970001808011f1282e097000180802008b42609700044540602004261770001808020084d0609700018084c0084c1a8270004408020983434467000180802050046c097000140c040100484097
  | 7, 0, 10 => 0x18084c0084c96307000440a0602008023e7000140c0200874123070001808020084d1809700018080200a2c26097000140c040100514307000140c040100512097000180401098f83a097000180802008f838097001040a06010043a097002200c0443804260970001808860084c1a0970021422060200802137000180802009949a097000100401098d48c097000140c040106812307
  | 7, 0, 11 => 0x440c930200802137000140c041d8041230700018160401028880970001808130d05c1230700018080200a2894307002480c91010041a097000140c04010052009700018080200a3c2609700018080200a2494097000191c020084c1a0970001808200084c123070001808020084d1a097001040c040100426007000180802250681230700044082401004260d70001458040100426097
  | 7, 0, 12 => 0x18080200a40940970001808020986812087000440c040084c7c1770001802130b87412307000180444098683a097001040c2e01004260970001808022784c7c097001600a06020080209700018080109a282e30700018080109a242e0970009c0a040100488097000100401099348c097000440c04010047c4a7000180401250741230700018a695010042609700018083b4a00426097
  | 7, 0, 13 => 0x18080109a402e0970001808020084d14087000440c040100426427000140c04010045e307001040c040102802097000180802009947c097000b00c040104c340970001c0c040100488097000140c041d8041a09700018083b00928123070009c0a0401034340970001808020084c1a0070001808022d84c1230700018d6020084c1a097000cc0a0602008020970001004013b04c8c097
  | 7, 0, 14 => 0x144404010047c0970009c0a044c0041a09700018083b0083494097000185c020084c1a0970025c0c040100426097001600c040084c2e097000b00c020084c3a0970001808020084d2c0970008448020084c1a4370009c0a02008343a0970001802130685c3a0970001808010685c3809700018040109874120870001808022f04c12307001600c040100494097000a80c810100426097
  | 7, 0, 15 => 0x440c040083494177000140c0401004126a700018d2020084c1a097000180802098353e0970001808020084c129e70001808020084d3a097000440c040104c34307000b00c041d804260970001808020084c120070001872020084c1a09700018080200a701a0970001936010983534097000440a06020041a177038140c0b020081a098000181e7b0084c123070001808020983532097
  | 7, 1, 0 => 0x440c041d8042630700018080200835460970001004012511812307000440c040102802447000440c0401004269070001808560084d1209700018080200928126a7000180802008354409700018084c0084c6a4b7000140c045080802097001a00c040104c3409700018080209998340970001808020084d40097000440c020084c3a30700018423c01004260d7000440c040100426897
  | 7, 1, 1 => 0x144404008342e097000a80c040112834097000140c0401004e6097000a80c0426004264b700160220602008021370001850020084c1a0970001002130b91812307001a00c020084c3a0970001808025280426097000100444098688c09700014dc04010041a0970001808010985c126a7000440c020084c1a1d7002900a060200802097000180401099983a097000440c04010041a1c7
  | 7, 1, 2 => 0xa80c02009283a0970001808025504c1a0970001808022d84c6a097000100401099181208700018ac01098343a097002900c040100494097000a80c040100426007000a80c04098682e097002a40ca801004260d70001842020091026437000440c041d804260d7000080244098748c097000a80c041000426097000140c04010046c09700018084c0084c1aa770029858040100426097
  | 7, 1, 3 => 0x440c0401004ca0d70001048020091026097000180802008302609700018080200ab4260970001808011b04c2e097000a80c2e010042609700018080256004263070016022063480802137000a80c010985c3a097000440c040113c260d70001808025584c1a097000184202098343443700008260d0d0748c097002900c040084c2e097000a852040100426097000140c7a0200802097
  | 7, 1, 4 => 0x18084c0084c7c4b7000140c02008f83a097000140c0401004c6097000140c04430041a0970301004012404c12088000440a2202008020d700014440401004cc097000a80c0f3d804260970302c42020504c1a0980004408020084c8c307000140c04010f834097000440c0401004266a70008808020083438097000180401228343a09700018da01099b03a0970001808230084c12087
  | 7, 1, 5 => 0x44540601004261d7000181e0e0084c1a0970001808131f0682e09700018d6020084c7c097001040a0602008020070029022060200802137000140c041b8041a0970001808020084d600970001808020092812af70001808200084c7c097000140c04010051809700018420401004260870001808021f12834097000900401098343a097000195c04010046c09700044540602008261a7
  | 7, 1, 6 => 0x9c0a04260041a0970001802131f05c3a097000140c04260041a4b7000140c04009102e097002c80a04010041a09700010ac01098348c0970001808010998c2e097000440c04010046c1370001808020990834097002c40c04010041a2f70008808020084c1a2f70302c08020084c12088000184202009941a4370001808010985c12af70001804011f1283a097000140c8e010041a097
  | 7, 1, 7 => 0x104802009941a097000196c040100426097000000c040100426006000140c04010041a007000140c04068682e0970001816041004c1a0970001808022784cc2097000180401099083a097000140c04100041a09700018080200870fe097028181691010041a0980001808020084c12b57000140c0401005680970001808022d84c7c097001040a06170080209700018080200acc26097
  | 7, 1, 8 => 0x140c2e010041a097002ec0c0401004260970009c0a0401004123070001808010985c123070001808020084d740970001808025c84c1a097000100401228348c097000140c010685c3a097000181e7b0084c7c09700018f6010983570097002dc0c040100426af7000840401098348c43700010da01099b08c0970009c82050200802097001040c040084c2e097000145204010041a097
  | 7, 1, 9 => 0x18040109b017e09700018040109a283a3070001808010985ca209700018040109a243a09700018020d2505c3a097000440c045f00802137000440c040100426af7000180802009103809700018080200af426097000140c040100412007000440c040104c7c1a70001804130d074123070001c82060200802097000180802009117809700018080200928a209700018080209a2834307
  | 7, 1, 10 => 0x1004011f1288c09700018083b620042609700018040a009103a09700018040109a403a097001a008020084ca2097001600c040104c3409700018083b00910260970030c0c0461004260d7000180802068683809700018080200b042608700018083b0986812307000140c5301004c2097000140c0f3d8041a097000440c020084c7c1d7000440a060200802447000440c040100426637
  | 7, 1, 11 => 0x2980c042b04c1a097000140802008359009700044820602008021370001002131f05c8c097001600c020084c3a09700018083b098343409700018a602009849409700014080e010041a09700018080200b1c26097000180401068743809700018080109b1812307003140c04010042609700018080205004120870001876010987412307000180825010041a097000440a06020081a1a7
  | 7, 1, 12 => 0x140c04010046a097000159404010041a097000440c0410004260d7000180801098358c097000187601098343a0970001808020084c30097000440c040100426307000440c0401034941a7000100401099088c0970016022050301004017000140c28010041a097000180802009d88409700018a601099842e097000440c040091026177000440a06010041a1d70001808020084d92097
  | 7, 1, 13 => 0x18080209868126a70016022060200426177003340a04010041a097000180802008d494097000440c01098342e1d70001444040100488097000440c0401004260d70001808560084c1230700018044f098343a0970001808020084d9809700160220602008024a7000440c0401004265170001808cb0100426097000440c0200834941d70001842020084d12097000440c040983434177
  | 7, 1, 14 => 0x18040109874126a7000140c04010049a097001f00c0401004260970006c0c0401004260970001804d0098343a09700010040109a288c307000195c91010041a09700010040109a248c09700010020d2505c8c09700014440401034340970033c0c2101004260d7000180801098d42e09700018080200b381a2f7000180401328343a0970001004130d11812307000440c040116c260d7
  | 7, 1, 15 => 0x10040a009108c09700010040109a408c097002900c040104c34097000140c0401004ec097000440c530100426617000440c0f3d804260d7000440c6901004260d7000144402008343a097003440c044c0041a09700018080200914123070001808aa098342e0970001842020084c86307000780c0401004260970004408020084c7c4670000802130e918123070001808550084c12af7
  | 7, 2, 0 => 0x1808020084daa097000107601098348c097002140c0401004260970001048020084c12307002900c020084c3a097000180801099342e09700018080200b50260970001808021b04c340970016008020084c8c0970001842020084c1a4370001808020084da6097000180823009102609700010760109918123070001808020084da40970001808020093494097000a80c02098683a097
  | 7, 2, 1 => 0x15b404010041a0970001808550084c1a097000440801098342e467003640c95010042609700018083b008d82609700018080200b60260970004408020083494467000440c0401004263570001458040100412307000144404010041a2f700018e0040104c1a09700018080200864260970001804011b04c3a0970001842020084c1ad770001808013b04c2e09700018040109835ac437
  | 7, 2, 2 => 0xa80c042b00426097000140c040111034097000440c0401004264d70001808020998c3409700010040109918126a700018080109b70123070009c0a04010047c097000180801098f82e0970001808020986812af7001040a06020042e09700014083c010041a097000145804010041a097000000a060200802006000100401328348c097000180801099b1b60970001926040100426097
  | 7, 2, 3 => 0x1808012505c12307000140c04010041208700018040109835c0df7000180802009146a097000140c02009103a0970001804010998c3a0970001808020084dbc097000440c0401004ec1370001808026e84c1a0970001804010987412af7000180802130041a0970009c0a0f020041a097000140c040085c123070001804131f0683a097000140c04012e41a0970001808020084d14af7
  | 7, 2, 4 => 0x29008020084c8c097001600c040100426307
  | 8, 0, 0 => 0xc0401004268904b8000006020041a4a0b825c000602008c4010982461000030080213068f83a098000140c0401004880d04c000000602008261a048c1c0006020080213068255f00003011c6020084c1a0980001808020084c1ae204c0000c21020080213048c200005030100401098f813000030080213600343a098000a80c0401004260921c0000c040104c1a3e0d026000067081004010983413000150195c040100426098
  | 8, 0, 1 => 0xc0401028024404b800000602008021348025c000601004260d0eafc1300003010da02009102609800018080200b98260d04c0002206020080213069860000602008f601098246100003010040109b941a0980001804940084c1a1d04c0000c2102008021306826000000881808020084c7ce0000018040109874123070001808e401004260918400008020084c1a172302600006298100401098f8130000001808020084d14307
  | 8, 0, 2 => 0x880c0401004266604c000005803010040109825c0006021b4041306868130000301098020084c7c098000000c020084c1a1d04b8000ce902008021306826000000301004010687012e00030100244098342e09800018162101004260d04c001d006020080213068260000602008021306b581300000018083b0084c1230700018080200910260904400008e701004260d2302600041030100401098341300003010040109a287c098
  | 8, 0, 3 => 0x140c0401005140d04c0000c0401004260d04a0a0000b020080213069181300003009d401098343a0980001808020084c1a5104c0000c0401004260d70026000050301002130685c130000301004016704cc609800018da020084c1a1d04c0000006020ec021306825c000602008021306824c10001501808020084c3a09800000220503010040106b8000a0629810040106826000111101808020084c1b0000301004010983508098
  | 8, 0, 4 => 0x181e040100426091840004e06021300213068260000602008028a06928130005901808020084c1a098003ac0c0401004260d04c00000110301002130685dc000702818080200834130000314c0801098342e098001380c0401004881304c0000c0426004260d0492e000050301098020083413000000440c04010041a4a70001808020084c7c093540000c0401004263e0490e000062981004010692813000032b808020084c7c098
  | 8, 0, 5 => 0x1936020084c1a1d04c00008024a004260d23026000000200802132302460e00030109801098342e09800018080200af0260d04c0000006020080213049a9c00110301004012204c1b0000301004016704c12308000140c04010041a0921c0000c040084d140d0b82600005032b8080200834130001501808020084c12af800018086d0113c260d04c00008020084c1a3e230260000602130040106928130002701808020983434098
  | 8, 0, 6 => 0x1808e726004260d04c0000c04010041a4a0490e000ee0301004010983413000150184204010042609803084080205004260d04c8000a0602008020d048be000000288808020083412e00033b408020084c1a098002a4220602008021306c0000c0401004260d0e0260000676010040109834130000303c08020084c1a09800018080200b04260d04c0005206020080213068260004e03008021306874130000301004010982496308
  | 8, 0, 7 => 0x160220602008021306c0000c2102008021326826000110301150020084c1b000088180802009102609800001480602008021304b800822a030100401098260000602004260d0b82487000030100401098f83a0980001808ef01004260d04c0000cae02004260d0b826000060782c0401098341300015018080231004260980009c0c04010042609184000002a0301004130d025c00a6030100401098f813000088140c0401004260d8
  | 8, 0, 8 => 0x2980c0b02008260d04c0000c04790080213068260000602008021306824f10000881808020983434098000a80c0401004266c04c000000602008023609825c000602008021306bc413000021b40401098348c0980001808020084c1af004c0005406020080213048c2000060200802130b824610001501808023d80426098000440c5302008021306c000002a0300802130e825c002a03011c8020084c13000030081401098343a098
  | 8, 0, 9 => 0x3440c0401004260d04c0000c0401005ec1306826000a603010040106928130000301004f50084c1a0980001808020084c1ac804c001e80602008021306826000580881808020084c130002701842020084c1a09800018080e01004260d04c0002206021300401098360000602008021306825e7000088180401098343a098000140c04010041a1d04c0005406020080213288260001103010040109a281b00003011ce020084c12308
  | 8, 0, 10 => 0x180801098342e1d04c0018606020080213068260001103010040109834870000308408020084c7c0980001808020084c1af904c000220657010040109836000ca03010040109834130000301004f80084c1a09800018080200910266104c0000c0b020080213048c2000a60301002130685c13000588140c04010041a09800014440401004260d04c0000c04010041a4a0e8260000602008021306825ef0000301004012404c1a098
  | 8, 0, 11 => 0x18040109834c21d04c001f806020080213068260000602008f601098f813000000180401098f83a0970001808e401004263e04c0019a0602008021306826000000281808020091012e0003010040109835f6098000000c0401004266304b8004406020080244098260002a0303c08020084c130000301004fa0084c1a09800018080231004263e04c000000602008021304abdc000602008260d3086813000000180802098f834097
  | 8, 0, 12 => 0x18086d26004260d04c0000c04012b00213068260000602009280109824610000301002130685dfc098000000a06020081a1a04b80054060200802130492e0000602008021360034130000314c08020084cc2098000181e043d804260d04c000440602008260d0d026000040102802130691813000028184204010041a09800018080200910264204c0000c04260080245068260000601005fa13068741300015018080200b3826098
  | 8, 0, 13 => 0xc040100426091838000006020081a4a0d025c0005030100401068246100008a980c0401004260d8000140c04011ec020d04c00000060213002130692dc00000301002440985c12e000308408020083494098000000a06010041a1d04b8000a0602390040106826000220300802130687413000001040c040100426097001040a0602008020d04c0000a0602008c401068260000602244040109834130000301004010983412a78
  | 8, 0, 14 => 0x18086d0100426091840000c0431004260d0b826000000301004010994412e00000180401069283a097002480c0401004260d04c00000060204c1a1a0b825c002a0301004010985c130000301200020084c1a098003640c0401004260d04c0000c0401188020d2502600011030100401098343b000030840801098342e098000140c04010041a6c04c000000602080021306825c0011020080213069181300003010040109835fe098
  | 8, 0, 15 => 0x18080200b38263e04c0000c04013a802130682600006810100401098341300003010da020084c1a098000180401098343a9a04c0000c0401004260d808260002c03010040109824610000303c08020084c7c098000180801098342e091840000c2101004260d308260000602008021306ae013000030100444098343409800018920401004881304c00054060239c0401098260000003004260d0b87412e000301004010692812308
  | 8, 1, 0 => 0x140c0f02008020d04c0000c041e008021306826000000314c04010998412e00000181e7b0084c1a097000a80c0b02008021304c00000110301004012204dc000401004260d30918130001601808020084c1a0980001808020084c7c0925c0000c5302008024409826000000200802131f11812e000281808020983434098003680c0401004260d04c0000c0401004260d04822000050301004010690013000030080244098343a098
  | 8, 1, 1 => 0x140c04010041a0925c0000c0426008024409826000110301004620084c1b000138181e040084c1a098000140c04010059c0d04c0020a0602008021306826000060200802130682609000000440c040104c1a1a700018090301004260d04c0000c04010048813450260000629810041306868130002701808020084c123080009c0c0401004263e04c0002206108100401098360000503008021306874130000281808020083438098
  | 8, 1, 2 => 0x18084c0104c1a1a04c0002206020080213068c2000002c0440c040100426e000881808023d804260d80001808020084c1adb04c0000c0401418021306826000060226c04010983413000000440c020084c1a1d7000440c0472008021306c00054060200802131f0260000602008268a0686813000740440c0401004260d80001808020084c7c1704c0000c0f02008020d250260000629808021306874130004401808020084c1a098
  | 8, 1, 3 => 0x140c04010041a1704c0000c04014200213068260000002004260d0b91812e00031300401098343a0980001808016704c1a1704c0000c040100488130490e000d91501808020084c13000030080213450343a09800000080200834944604b8000c047380802131f02600000030100401098d412e000881808020084c1a6c8000a80c0401250021304c0000c040141c021306826000060781002130685c1300003010040a0084c12308
  | 8, 1, 4 => 0x18089501004260d04c0000cae01004260d0e8260000503011ce020083413000020080244098348c09800018160401004263e04c0004e0602004260d0b826000eb0881808020084c1b000688140c04010041a0980001a140401004260d04c0002206020098401098360001103010040109824610005b81808020084c1a09800018080209834340921c0000d0902008021306826000270301004010692813000032b808020983434098
  | 8, 1, 5 => 0x440c0f02008021306c000000602008027609825c000602008021306826190000301002130685c12f38000a80c040084c1a1704c0000d0b0200802130682600021020900401098341300003010040a3104c1a098000440c0401004260d04c0000c0401004260d2a02600006020080213069c81300011018420401004260d8000a80c04010041a4a04c000000602008021326825c002a03010da020084c130000300802130687412438
  | 8, 1, 6 => 0x180401098343a096fc00022060200802130692e00000088100401098348ce00030121e020084c1a09800414540602008021304c0000c040125002131f02600053020080213069181300008818080200b38260d800018080200910261d04c0005406020090e0109826000ee0881808020084c1b0008701808020084c1a09800018083b0100426091840000a06058100401068260000686810040109824610005301808020091026098
  | 8, 1, 7 => 0x1842020084c1a0921c000084c01004260d230260000657084040109834130000302c0801098342e098000000c0401004263e04b800004102818080200825c0005030100401068f8130000889c0c0401004260d8002980c020084c1a1d04c00008020084d140d230260000503011220200834130000301076020084c1a09800018080209834341d04c0000c0b02008020d25026000068681004010983413000440a80c040100426098
  | 8, 1, 8 => 0x100401098348c0921c0015c0401004260d23026000b71501808020084c13000370180401098343a098002480a0602008020d04c0005406020081401098260001103010040109834df000030100401068f89409800018086d01004263e04c000222a0301004010983600011030100401098342f0000281808024a0041a098000000a060200802091838000c0401005fa13068260000688010040109834130001101808020084c12308
  | 8, 1, 9 => 0x30c220602008021306c0000c0401188024409826000060225002130685c130000001808010985c123070001808020084c1a4204c00000060200888130d025c0a060581004010983413200150180895010042609800018420401004881304c0000c0401004260d888260001103011ce020084c1b0000301004940083494098000180801098347c1704c000000602008024a048c1c0006021b404940084c1300003010040109834e2098
  | 8, 1, 10 => 0x1842020084c1a1d04c0000c04013100213048c2000001601808020084c12e000345008020084c1a098000004e0502008020d04b800000602004260d0b825c00110302c08020084c1b0000001808020084c120870001808020091026091840000c0401004260d898260000602008021306c48130000001804012204c3a0970001842040104c1a1a04c000222a030100401098260000503010da0200834130002081808020091026098
  | 8, 1, 11 => 0x180401098343a091840000c023d804260d0e826000060200988010983413000033900401098343a0980001816042b004260d04c0000c0436804260d0b82600005030100401098246100003010980231004260d80001804620084c1a1d04c0000c040084c1a17808260000602008260d0d02461000000180413068683a09700018086d010041a4a04c0000c0401188021348026000410281808020084c130002701808020084c7c098
  | 8, 1, 12 => 0x18420401004ca0d04c0000c04540080213068260000601004260d700741300003010040a009101a098000a80c0401004266104c000220602009280109836000000881808020084c60e008a81808020084c1a09800018040109834d81d04c0000c53020080213048c200006248100401098341300003010040a0084c7c09800018420401004260d21c00152060200802130682600011030100401098347d000020080213068748c098
  | 8, 1, 13 => 0x9c0a0401004260d04c0009c0602004260d0b8260000605810040a0983413000028180802050041a09800000d00602008021304b8000c04260080213048c200011030100401098f8130000303c0802009102609800000220602008021306b8000c0401005824409826000000301004010999812e000314c08020084c1a098001380c04010041a4a04c0000c0401004268a048c2000580301004010983413000030122c020084c1a098
  | 8, 1, 14 => 0x440a0602008020d04c0000c0401338260d0d0260002102008021306918130000381808020084c1a0980001808020084c1243184000002a03010040125025c000657010040109824610000301098020084c1a098000000c042b004260d04b8002206021b4040109836000000200802440991812e0003010040109c601a098000181e040104c1a1a04c0000c0401004263e8b826000cf030100401098341300003010040109a281a098
  | 8, 1, 15 => 0xc2101004260d21b8000006021b4021336025c0004011ec021306918130001381808020983434098000000401098343a4604b80008e401004260d2302600006020080213068248700003011e40200910260980001804016704c1a1d04c000080231004260d23026000060246404010983413000000a80c040084c2e0970009c0c0401004881304c00000040104c1a1a23025c000602130045b09834130000303c0401098343a098
  | 8, 2, 0 => 0x1808028d004260d04c0000c04010046c13048c20002a03010041306868130000301004010983412d7800018080200910901304c000224e0301004010983600027030080213068741300003010040109834122f8000440c040084c1a1704c00008020084c1a6c230260000503010049800834130001501808020091026098000100401098348c09184000220602008020d250260000601004260d0e8249700003010040109834126a8
  | 8, 2, 1 => 0xc04010047c4a04b8000c0b0200802440982600000088a80c040100426e000301004011b04c1a098000440c0401028021306c0000c04013e80244098260002a0314c08020084c130000301004010983412df80001808020084c3a09184000540601004260d0e8260000601004260d0b8741300002818080200834c2098002980c040100426091840000c048d80802130682600000028180802008f812e001101808020084c7c098
  | 8, 2, 2 => 0x1808020084c1b1e04c000000602008021321025c002a0301098020084c13000078100401098348c09800018080109834c21704c0000d1d020080213068260002a03010040109a2813000030100401098343a098000000c040084c7c1704b8023806020080213068260000602008020d309281300003010da020084cc20980001808020084c7d1204c0000c042600802131a8260000673808021306874130000302c08020084d12098
  | 8, 2, 3 => 0x281808010685c12e000301004940091026098000100401098348c0925c000440602004260d0b82600006020080213900341300013a9808020084c1a098002c40c0401004260d04c0023e0602008021306826000a603010046209834130000200802ce098348c0980001816020084c1a1d04c0000c040100488131f0260006e03010040109834130001101808020083494098
  | 9, 0, 0 => 0x1501808020084c1a098030100401098342e0981381808020084c1a09803010040109834124b8000100401098348c0970301004016704c1a0980303c08020084c1a09803010040109834d8098030100401098341230803010047b0084c1a098000180401098343a09703011c8020084c1a0980301004620084c1a09800018080209834340970308408020084c1a0980001808020091026097
  | 9, 0, 1 => 0x1808020083494097000140c04010041a0971101808020084c1a09803010040109834c20980001808020084c7c0970881808020084c1a098000a80c04010042609703010040a0084c1a0982701808020084c1a09803010da020084c1a0980001808020084c1a0970301004940084c1a0980001808020084c12307030100401098347c0980302c08020084c1a09803011ce020084c1a098
  | 9, 0, 2 => 0x30100401098343a0985301808020084c1a0980301004010983412438032b808020084c1a0980301098020084c1a09803010040109a281a098000440c0401004260d70314c08020084c1a0980281808020084c1a0980301004012204c1a098000180801098342e097
  | 10, 0, 0 => 0x1808020084c1a097
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 58
  | 6 => 67
  | 7 => 76
  | 8 => 85
  | 9 => 76
  | 10 => 67
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf003c0ffffffff01ffff1f9ff0000000ffffffff000000000000000000ffffffff01f83f1f9e3ffe000000000000ffffffe000000000000000000000000000000f01fc00fff00000fe00001fe000f003c0000fff0001ffc0001fc001e03c0000000000000000000
  | 0, 1 => 0xffffc00fff00000ffffffffe00f00000000000000fe000000000001e03ce38e38ccf1c738dc59a001e03cff8ff8fc00000000000ffe03c0000fff00ffffffe01fc0f003c0fc0ffff001ffff1f9fffffffff0000000000000000000001e03c0000000000000000000
  | 0, 2 => 0xfe03ff000fffff01ffffe01ffffe1fc3fffffffffffffffffff001e03cfffffffff00700c0418ffe0000ffffffff0000001ffff0000000fc0fc0f001f83f1f9e30ffe3c3e381c733f038c73c4650000000fffffffffffffffffff0000000ffffffff0000001f800
  | 0, 3 => 0xf01fc3cfff00000fe00001fe00ffe1fc3ffffffff00000000000001ffffffffffff0000001fffffffffff00000000fe07c0e061c001e03cfffffffff000001c400f0ffc3ffff000fffe003fffe030000000000ff800f1ff3fc01f8ffe1fc300000000fffffffffff
  | 0, 4 => 0xf01fc00fffffffffe00001fe000000000fff000000000001f80000000000000000001f83f0000000000000000000000000000000f01fc3cfff00000fe00001fe00fffffffffffffff00000000000fffffff00000000ffffffe00000000000fc0000000000001f800
  | 0, 5 => 0xf1ff3fc0000001e03c000ff80001ff00001f8001e03cffffffff00000000000001e03c1c71c7330e38c723a65001e03cfffffffff1c738dc59affe0000ffffffff00000000000ffe000000000000ffffffe0000
  | 0, 6 => 0xfff000000000001f800001e03cfc0fc0f001f83f1f9e3001e03ce3800000f000001c400ffe1fc3ffffffff0e00c020204001e03cffffffff01f83f1f9e3f01fc00000fffff01ffffe01ff001e03cffffffff00000000000001e03c0000000000000000000
  | 0, 7 => 0x1fc31c71c733f1c738c3a65ffe1fc31c71c7330e38c723a65001ffff00000000ffffffe0000ffe00000000000000000000000f01fc3cfff00000fe00001fe00001e03cfc0000000000001f800ffe000000000000fe000000000f0003ff000ffffffe0000001ff
  | 0, 8 => 0xffffffff0000001fffffffffff00000000fffffffffff0000000fc0000000000001f800001e03cff8ff8fcf1ff3fdfdfbffe00000000000000000000000ffe1fc3007007030e00c020204001e03cfffffffff1ff3fdfdfb0000000e38e38cc01c0381c182
  | 0, 9 => 0xe380001c70000198ffe0000ffffffffffffffe0000001e03c00000000f1c738c0000ffffffffff00000fe00001fe00f01fc000000000000000000000fffffff03f03f0ffe07c0e061cfffe03cff8ff8fcffffffffdfb000000000000000f1ff3fc0000
  | 0, 10 => 0xffe1fc30000000000000000000f00000000000000fe000000000f01fc3cfff00000fe00001fe000fe03ff0000000001ffffe01fffffe03ce38e38ccfffffffc59affe1fc3fffffffffffffffffffffe1fc3000000000e38c723a65001e03cfffffffff1c738c0000
  | 0, 11 => 0xf01fc3ffff000fffe00001fe03000000000000000000000000000000000fff00000fe00001fe00001e03cfc0fc0f001f83f1f9e30f003c00000000000000000000001fc3cfffe38ccf1c738dff9affe1fc3ffffffff0ff8ff3fbe7001e03cfffffffffffffffffff
  | 0, 12 => 0xffe1fc30000000000000000000001e03ce38e38cc0000000000000000000000000001f83f00000001e03cff800000f000001fc00001e03ce00e00c001c0381c182fffffff000fff0001ffc0001fc000000000000000f1c738c0000ffe00000000000000000000000
  | 0, 13 => 0xe38e38ccf1c738dc59a001ffffffffffff0000001fffff01fc3cfffe38ccffc738dff9a001e000e3800000f000001c400ffe1fc300000000ffffffe0000ffe1fc30000000000000000000000000000000000ffffffe0000ffe1fc3ffffffff0e38c723a65
  | 0, 14 => 0xffffffff01f83f1ffffffe1fc3fc7fc7f30ff8ff3fbe7001e03ce38e38cc0000001c59affe1fc31c7000000e000003a00001e03ce38e38ccf1c738dc59a0001fc31c71c73300000003a650000000000fffff01ffffe01ff0f003c0000fff0001ffff001fc
  | 0, 15 => 0x1e03c00000000f00700c0418001e03cffffffff01c70000198001e03c000fff0001c70000198001e03cffffffffffffffffffff00000000000000fe000000000001e03ce38e38ccf1ff3fdc59a0fe03c0000fff0001ffffe01fcffe00000000000000000000000
  | 1, 0 => 0x1e000fff00000f000001c400f01fc00fff00000fe00001fe00001e03cfffffffffffffffffff00000001c71c7330e38c723a65001e03ce38ffffff1fffffc5fff01fc3c0000000000000000000f00000000000000ffc738c0000fffffff00000000ffffffe0000
  | 1, 1 => 0x1e03c00000000f1ff3fc0000ffe00000000000001f83f00000001fc3ffffe38fff1c738dff9bffe1fc3000000000e00c020204001e03cff8ff8fc01f83f1f9e3fffffffe38e38ccf1c738dc59a0000000000e3800f1c738c0198f01fc3cffffffffffc738dff9a
  | 1, 2 => 0x1e03cffffffff01c0381c182ffe1fc31c01c03000380703861000000000000000f1c738c00000f1e3fce38fffccf1fff8dc5fe001e03ce38e38ccfffffffc59affe0000ffffffffffffffff9e300000000000000001f83f00000001e03c000e380001c70000198
  | 1, 3 => 0xf0ffc3ffff00000fe00001fe00ffe1fc30000000000000000000001e03cfffffffff1c738dffff0000000fc0fffff01ffffff9fff01fffffffffffffe00001ffff001fc00fff000000000001fe00f01fc3cfff000ccfe0038dfe020000000fff000000000001f800
  | 1, 4 => 0xf01fc0000000000000000000000f003c0ffffffff01ffc0001fc001e03cfff00000f000001c400ffe1fc3ffffffffffffffffffffffffff03f00000fe000000600fffffff00000000fe07c0e0000001e03cfffe38ccf1c738dfd9a001e03cfc0fc0f001c0381c182
  | 1, 5 => 0x1e03c0000000000000000000ffe0000fc0fc0f0ffffffff9e3ffe1fc3fc0fc0f00ff8ff3fbe7fffffff00000000fe0000000000f003c0000fffff01ffffe01ff0fe03c0000fff0001ffffe01fcffe0000fffffffffffffffffff000000000000000ffffffe0000
  | 1, 6 => 0xffffffffffffffff1c738dc59a0000000000fff00f1c738c0198ffe1fc30000000000000000000001e03ce38e38cc01c0381c1820000000fc0ff8f0f1ff3fdf9fbf000000fffffffffe000000000fffffffffffffff01f83f1f9e3ffe1fc303f03f0ffe07c0e061c
  | 1, 7 => 0x1e03ce38e38cc0000001c59a001e03cfffe38ccffc738dff9a001e03cfc0fc0f0f1ff3fdf9e3ffe0000fc0fc0f001f83f1f9e30000000fffffffff1c738c0198ffe1fc30001c7000038c0000640f003c0000fff0001ffc0001fc00003ff000fffff000000001ff
  | 1, 8 => 0x1e03cfc0ff8f001ff3f1f9fb0fe03c3000fffff01ffffe01ffffe1fc3fffffffffffffffffff0f1e3fc000fff0001ffc0001fcf01fc00fffffffffffffffffff0000000fff00000fe00001fe00fffffffff8ff8fcf1ff3fdfdfb001fffffffffffff1c738dffff
  | 1, 9 => 0x1fffffffffffffffffffffffffffffffc0fc0f001f83f1f9e3ffffffffffffffffe00001fe00ffe1fc31c71c73300000000000001e03c00000000f1c738c0000001e000fffffffff000001c400001e03ce3fe3fcfffc7f8fc79e000000000000000fffffffffff
  | 1, 10 => 0xffe03c000000000000000000000000000ffffffff0000001ffff001e03cfffe38ffffc73ffff9b001e03cff8fc0f0f1f83f1fde3001e03ce38e38ccfffffffffffffe03c00001c7000e38c720064f01fc00fffffffffff83f1ffe300003c0000fff00000000001fc
  | 1, 11 => 0x1ffff0000000000000000000ffe1fc3000000000e38c7200000fe03c3000fff3301ffc7201fd0ffe3ff000fffff01ffffe01ff0fe03c30001c7330038c720065f01fc00ffffffff00000000000fffe03cfffffffffffffffc59affe1fc3fc0fc0f001f83f1f9e3
  | 1, 12 => 0xf01fc00ffffc0f0fff83f1ffe30000000fc0fc0f0f1ff3fdf9e3ffe00000000000001f83f00000ff1ffc0ffffff00ffffc01fffcf01e03ce38e38ccffc738dc59a001ffff03f03f0f0000000061cfffe000e3800000fffffffc400fffffffffffffff0000001ffff
  | 1, 13 => 0xf00000000000000ffc738c00000000000fffffffffffffffffffffffc3cfffe38ccfffffffff9afffffffe38e38ccfffffffc59a0f003c0fffffffffffffffffff0f1ffffffffffff01ffc01ffffffffc00ffffc0f0fffffffffe30000000fffffffffffffffffff
  | 1, 14 => 0xfffe03c0000000000000000000ffe00000000000001ffc000000ffe000000000000fe000000000ff1ffc0ffffffffffffc01fffc0fe03ff0000000000000000000f01fc3cfffff8fcffff3fdfffb001fc3ffff000ff0000001fe030000000fff000fffe003fffe03
  | 1, 15 => 0x3f03f0ffe07c0e061c000003c000e38cc01c738c019a001ffffffffffff01f83f1fffffffffffffffffff01ffc0001fcf0e1c031c7000330e000723a010f1e3fcff8ffffcf1ffffdfdff001ffff000000000000001fffffffffffe38fffccf1fff8dc5fe
  | 2, 0 => 0xffffffffc0ffff001ffff1f9ff0f0000000000000f1fff8c00000f1e3fcfffffffff1fff8dc5feffffc000000000000000000000ffffffffffe38ccffc738dff9affe03c0fc0ffff0ffffffff9ff0fe00000000000001ffffe0000ffffc00fff00000fe00001fe00
  | 2, 1 => 0xfffffffffffc0f0fff83f1ffe3ffffc00ffffffffffffffffe00fffe03c00000000ffffffe00000f1e3fc0000000000000000000ffffc0000000000ffffffe0000fffe3fce38fffccfffffffc5feffffffffc0fc0f0ffffffff9e30f003c0000fff00f1fff8c01fc
  | 2, 2 => 0xf001c001c7000000e000003a00fffffffffffff00ffffc01fffcfffffffffffffffffffffe0000fffffff000fff00ffffffe01fcffe000000000000f1c738c0000ffe0000000000000e38c720000fffffffe3800000f000001c400fffffc0ffffff00ffffffffffc
  | 2, 3 => 0xfffffffff1c738c0000fffffff00000000f1c738c0000ffffffffff00000ffffffffe00ffe03c0ffffffffffffffe01fcff1fffcffffffccfffff8dfffeffe03c0000fff0001ffc0001fcf01fc00fff00000ffc738dfe00f01fc3ce38e38ccf1c738dc59a
  | 2, 4 => 0xfffe03ce38e38ccf1c738dc59a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xefd7fefffffffff7fffff7ffff8891222ffffffff48929260000aad36a7ffffffff5bfabf7f9e3ffe801049249255ffffffe9000bbe801049249255c9b6b6e0000f41fd00fff24900fe49491feac4f04bc8249fff0025ffc004ffcbbff6ff924924aa81242492153
  | 0, 1 => 0xffffd10fff6db55ffffffffeacfc8800049249255fedbdb69000113e07ce38e38ccf1c738dc59a337e4fdff8ff8fcc1b636d2153ffecbd86dbfff55ffffffedffc6f46fcdfc9ffff037ffff1fffffffffff924924aa81242492153337e4fd920920a881242492153
  | 0, 2 => 0xbe02ff000db6ff01b6b6e015344009006db6db557edbdb6deac99bd27affffffffe89792e0418ffe80102492490081242484eac2242485fc0fc0f013f83f1f9e31ade283e3838e33f0718e3c4c900000006db6db557edbdb6deacaad36a7ffffffff5bfabf7f9e3
  | 0, 3 => 0xffffffffffb6daaff6d6d9ffffeed1fa3ffffffff48b296620410017fefb6db6daa00000016fff552c95800000000a405408061c99bf27efffffffff9d7bafc59ab0fb437db6000ffda003ffb003336c0d86d8ff854f3ff3fcddf86640d810000000036694d0feed
  | 0, 4 => 0xfc9ff22fffffffffedbdb7feacaad36a7fffb6daa5b682d1f9e3aad36a7db6db6ff5bfabf7b1438891222db6db6ff48929260000f77fdfdfffb69a8ff6d6d9fffffffffffffffffffc9b6b6f2153fffffffdb6db6fffffffffb1536406d00fc9249003649491feac
  | 0, 5 => 0xaad36a7924924aa01202412143bbe801049249255fbffbfe9000337e4fdb68ff8a8a1ff2496dfb99bf27effffffffc996b2f0112113e07c8e38e3998f1ce3b1b3699bf27efffffffff9d7bafc59afff9232ffffffffc9b6b6e0000fffb6b7db6db6fffffffffb143
  | 0, 6 => 0xe417d00fff249007e49491feac337e4fdfe0fe0f893fc3f9f9f3113e07ce38a2888f145289c59acc91b22ffffffff4c92d260204bbff6ffffffffffdbfebfff9f3f41fd009244925580929272000bbff6ffffffffffc9b6b6f2153113e07c8208208881042090112
  | 0, 7 => 0x1129f9355555566f1c738caa65eec1f831c71c7330e38c723a650017fefdb6db6ff7edbdb7b153ffe801049249255c9b6b6e0000f53fd7cfffa6988ff4d699ffbe753ed7cfe9a6988b74d699ffbeffe801049249255ffffffe9000f4082ef492924aafe494909153
  | 0, 8 => 0x8891222ffffffff48929264eac776eddd00000000b76d6d9ffff2242485fc0b40a013682d1f9e3337e4fdff8ff8fcf3ff3fdfdfbffe80100000000081242480000cc81b02007007030c00c020204bbff6fffffffffffbffbfffdfb0012024e38e38cc51c2385c182
  | 0, 9 => 0x4504948249e790025cf4004fbcfff9232ffffffffffffffe9000113e07cc30c30ccf1c738d8112ffffffffffb6daaff6d6d9fffff41fd009240000080000012000ddbdb7a03f03f0fec07c0e061cfffe4fdffaffafdffffffffdfb336801049049054f3ff3fc9000
  | 0, 10 => 0xeed1fa3924924aa00200402041f40c9006db24900fe49490deacfdbff7efffb6daaff4d699ffbe03600dd0000000001242480153fffe07cebaebaddfffffffd59a6640d816db6db557efbdf6feed6640d810000000006284503a6599bf27efffffffff9d7baf8112
  | 0, 11 => 0xf41fd27fff249aafe49491feaf4504948249a6900254d4004fbc44049006db249007e49490deacbbff6fffe4fe4fa93fc3f9f9f34f04bc8249b6d00256d4004ffc113fd7cf7de79ccf1c738defbeeed3fa7ffffffff5ffaff7fbe7113e07cefbefbddffdffbfdfbe
  | 0, 12 => 0xeec3f87904904a201202412143113e07ce38e38ccc18630d01122242485d80d80f013f83f1b143337e4fdff8b68a8f36d2d9fdfb113e07ce20e20c891c4389c192fffffffb6dfffaaa5ffe496fff112801041041044f1c738c8000fff9232924924aa81242480000
  | 0, 13 => 0x6186184470c3184c4888897fefffffffff48929276ffff53fd7cfffe79ccffcf79dffbe101e000e3820800f041081c488ffe9f9359659677ffffffeb041eec1f831041042200200402041112801049249255ffdffbe9000eed1fa3ffffffff4ebad763a65
  | 0, 14 => 0x2242485fc9fc9f013f83f1ffefeec3f87fc7fc7f31ff8ff3fbe7113e07ca28a28888104209459aeec1f831c7145220e284503a65bbff6fff3cf3ceef1e73cde5db0001f831451452200000002a6500000000004925500929260000efc4bc86dbfff557fffff6dffc
  | 0, 15 => 0x112c05800000000a005008041899bf27effffffffe9d7b2f459a99bf27eb6dfffaaa1d7a09459a337e4fdffbffbfdffffffffffff40800049200000fe494909000bbfe07cebaebaddfbffbffd59a0be02d8000db65501b6b6e0150ffea495900900a081242492143
  | 1, 0 => 0x901f000fff24900f841081c488fedffa7fffb6daaff696d1ffef99bf27effffffffffdffbfdfbe00000000c30c3110e18c321a24113e07ce38ebaddf1d7bafc59af53fd7c9248208881042092112fda801049249255ffdffbe9000776eddd00000000b76d6d9b153
  | 1, 1 => 0x337e4fddb0db0fcf3ff3fdb153ffe801049249255dbfebfe9000113f47ff3ce38eef1c738de59b44009000000000004004000204337e4fdff8ff8fcd3fe3fdf9f3ffffffff3cf3ceef1e73cde5db112c058618e3844f1c738cc598fdbff7effffffffffdffbfffbe
  | 1, 2 => 0x99bf27effffffffd9d6bafc192eec1f831c41c4320238070386199a801049249255f9d7bae80005f3ebfce79fffccf5fff8dcffe113e07cebaebaddffdffbfd59afffb6b7ffffffffffffffff9e3aac0000492492555bfabf69000113e07ca28e3888a1c7209459a
  | 1, 3 => 0xb0fb437db6000aada002d9b003cc81b020040040200000000000113e07ce79e79ccf1c738dcfbe2242485fc0fd2f513fabf7f9e3f41ffeffffb6daafe49491ffff0017d00b6d2490000000016eacb03b434db6000ccda0039db002a013400fff249005a48091f8a0
  | 1, 4 => 0xfc9ff22924924aa80000012000cf95beaffffffff6dffd264ffc99bf27efffb6daaf945289c59aeec1f837df7df777efbdf6feedddbdb7a03f02d0aec05408061cddbdb7a0360360fec07c0e0010b13f47cfffe79ccfbcf39dfdba99bf27efe4fe4fa91d43a9c192
  | 1, 5 => 0x99bf27e924924aa81042090112ffea495fd2fd2f5ffffffff9e36642d85fc0fc0f017f87f1fbe7fffffffdb6924aaff6d6d9b1534f04bc8249fff5525ffd264ffc4fe4bd8249fff5525fff6e4ffcffe80106db6db55ffffffedeac0000000492492557edbdb69000
  | 1, 6 => 0xffffffffffffffff9f7befe5db99ac2586dbfff55f9d7baec5986640d810000000000200402041113e07ce38e38ccd1c638dc192336e4ddfd8ff8f4f3ff3fdfdfbfc99222fffffffffedbdb69000fffffffffffffffdbfebfff9f3cc81b0201f01f076c03c06060c
  | 1, 7 => 0x1606ca28a28880000001459a113e07cefbe79ccffcf79ddfbe337e4fdff0ff0fcf3ff3fdf9f3ffea495fc0fc0f093fc3f9f9e399bd27afffffffff9d7baec598eec1f831451c7220438c402a65efd7fefb6dfffaa25ffe416fff00002ef000924aa00000000153
  | 1, 8 => 0x337e4fdfe8ff8f8b3ff3f9fdfb0ac02830005967700b29660041cc81b026df6df577edbdb6deac5f3ebfca69fff88a5ffe094ffef41fd00fff6db55fedbdb7feac00000006db249007e49490deacfffffffffcffcfef3ff3fdfdfb113fffff7df7deef1c738defff
  | 1, 9 => 0x17fefffffffff7edbdb7ffffffffffffe4fe4fa93fc3f9f9f3ffffffffffffffffffffffffffeec1f831c71c7330830862204199bf27edb6db6fff9d7baf8112989f222fffffffff8d39a7c488113e07ce3be3bcdfdc7f8fc79e0000000000000003649490deac
  | 1, 10 => 0xffecbd8000924008124248015000000002492490000000004eac113e07cebae38ddfbc73bfd59a337e4fdff8fe8f8f3fd3f9fdfb113e07ce38e38ccf7cf79ddfbeeec0b800c31c7110e38c721a64fedffa7fffffffffffbff7ffef4404bc8249b6d0024494004ffc
  | 1, 11 => 0x17fef924924aa00000012153eec1f83186186330e38c7230414fc4bcb249fff3325ffc624ffd1bfe2ff820db6ff81b6b6f01530ac02830001863300308620041fc9ff22ffffffffc8929272000ffff27efffffffffffffffd59aeec3f87fc4fc4f213f83f1f9e3
  | 1, 12 => 0xf65fd85ffffc9f0fff97f1ffef336a495fd0fd0f4f3ff3fdf9e3ffe80104804805093fc3f89000ff1ffc8ffffff00ffffc91fffcf53e07cebae38ccffcf79dd59a0015b6a02d02d0a0000000061cfffe010eba69a55fffffffd488fffffffb6db6daa81242496fff
  | 1, 13 => 0xf52801049241044ffcf79c90008891222ffffffff7edbdb6deacffffd7cfffefbddfffffffffbeffffffffbefbeffffffffff5db4f04bc86dbfff557fffdb6dffc4f17fefb6dfffaa25ffc016fffffffd95ffffdbf5fffffffffef2242485fdbfdbf57ffbff7ffef
  | 1, 14 => 0xfffe07c8208208881242490112ffe801000049200a5ffe480000ffe801049200000ff6d6d89000ff9ffeaffffffffffffdb7fffc0be02ff000924aa01242480153f77fdfdfffff9fcffff7fdffff0013427924000aa000000120030000000492000555a001b69000
  | 1, 15 => 0x1b01b056c03c06060c012007c000c30cc018630c01122257feffedfedfa13f83f1fffffffffffffffffffedfff6f6fffa0c1403186000330a0007230017f7effdff9ffffcf7ffffdffff0006dcd0000000000000016fffffffffff7dfffeef5fffcdefff
  | 2, 0 => 0xffffffffedffffab7ffff9ffff5f2801041049244f5fff8c8000dfbfbfefffffffffdfffafcffeffffd109240000081242492000fffffffffff7deeffef7ddffffffeefddfdbffff5fffffffffff0be00100004925501b6b6e0000ffffd10fff24900ff6d6d9feac
  | 2, 1 => 0xfffffffffffedfafffd7f9fffffffff32ffffffffffffffffeacfffe07ccb2cb2ddfffffff91125f3ebfc8209248881242090152ffffd10db649255fffffffb000fffebfcefbfffddfffffffdffefffffffff6ff6ffffffffff9f35f2cbd8659fff44f5fff8ccffc
  | 2, 2 => 0xe401d001c7041000e084103a24fffffffffffffaaffffed9ffffffffffffffffffffffffffb153ffffffffffffffffffffffffffffe801041041044f1e73cc8000eec0000082082110e38c721000ffffffff3cb2caaf1652c9e5dbfffffd8ffffff55ffffffffffc
  | 2, 3 => 0x99b9232fffffffff9d7bae8000fffffffd34d34eef1e73cda153fffffffffffffffffffffffffffffdbfaffffffffffffffedffcff3fffcffffffccfffff9dfffeffecbd8249fff00a5ffe484ffcf53fd10fff65944ffcf79dfeacf53fd7cf3ce38ccf1c738de59a
  | 2, 4 => 0xfffe07ce38e38ccf1e73cdc59a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 104 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 104 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 289 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 289 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 289 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 289 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 9 0) :: stateWiresD n (ids >>> 9)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 9 0) :: stateWiresS n (ids >>> 9)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 14
  | 7 => 540
  | 8 => 580
  | 9 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf8729926e01900cebf575509bdb62a1fbcb5a07eb8f94ca5af7e1153ae541c6e88c761c0759866ed60cd4dcf35a946fa1641fefc00ff5243
  | 7, 0 => 0x1bf5e1041bb37d8c1b8667f21ae869901a7c3e5219f6988819011df918c949bb18b8204618734bb317bf34b416d9da46165ad6cc161547e0155b231b1513d52b150872d614cb53df13b0aa69137d159a13675ed8130cb9c812373fbc10d0e74110ac647410a1038e105fae6e0f951dac0f3ad1d20e657e930d95bd550cf472090c51f0e90ac65b250a7485a109423bd809380fd4092bffe9091783d607c4f17b0755a699074f5184072f7f9a0703f3cf06b831c8064302cb060dadcc05e505e704c274a204bc7839049c212e048b09aa0488472a02d6b59702c0323a0285c8da01c0a2e70184448501701e9d01520e1400fc454700e3454100a9a47500a943aa
  | 7, 1 => 0x34a6bbf33493d50e347ab70e3449995d33a2557d335a973e330fd5ca327888863245056c31df1fd53171993f30e893b330be63352f30353c2f2ce4cc2e08965c2df7d7e62dc2b55f2db8c1c32d7e1fcd2d5eedfb2d3c4e342cf997152c89e7172c76e7bc2c5edd722bdfc8002bb7946e2aff62512a9d141729e348752931c02928f77bf628a985ec27085b0226bde4b62699e792265d76572604191425fbf885255ab8c62559c8a3254d36b0249ed59223d66c0123981680234d7525231151c222ee6797228d49a222776461222f34b6214d3cad21418647205e06a12014f6c6200418631ff036351fa1abf61f83d1e61ec5cdd51e7de7211cf51ab41c2ddfdb
  | 7, 2 => 0x5c8581a55c4423e25c19f3645bc1c96e5b2b97465a659f515a4f1bf45a2ad270587c401156b19186562127cf55e5f96d55a40304556012295402e19b53e2c52952d7e4e8505c8c794f794c924f746b474deb8f024ddd2f934d3e1ed84cc975b84cafc42b4bda97b44abae0384a50ca2949dd75b749d14abc4982a83a48a7e7ea4844f7ff480d3d37479b1e8f45d30e8d45c7f05643ed5e08435eeaeb42bf322f421dfd1941c9edef415f7a8a4128b8584062af313f61959f3ea6761b3e64f3fa3d9c9b3a3c2676c93bdd40a63b54e5a03a98b8af39e0f847399419c3395d73d23888c37638468b1c3804dfb937ffac0337f4cfd037246ae436e9b4de34b1ebf2
  | 7, 3 => 0x7a4dbe1a79a807f87923b56e787d4dbb77be71ec776d562d770960d075b65fd375ae762f7318b35072ba791d72b66a127261ed79725cb80172311bb171d703ac7168e67071153f2870c409cc709007b37014b70e6fea429c6f18b6bf6e7d88a06e295eb96e0b1dfc6df680d76def1a866da735336d778bd56d33b51a6cf2899a6c8448876c6df3a36bdbbe3f6b181bb96af397156a2a681b69cebe9e69c6793a679e9220679d2e7c66e391076602c52a655ad6176522b22b64e7d4c564e4a61b64b2fce3647e4f74646f49c664131d2e63e0daa3639ff5ea62e8142262ccf2c461c4ca0960fd27c85fe8db155fd8f5d75f57bf115ed58aa55e21f32a5d2738d7
  | 7, 4 => 0x956f33f793f85ae692cbdb9a923e8a8f9113a2ba8ff1716e8f58542e8f0439188ef38f198eac1c1c8e756af48e1e958b8e112fb38d6196138d025f3b8b4205528afb01f28aa6c8a88a6c67b38a36db318a2b5d9889aaf21e89a81592898c180c88b31da2880948ff87e6404787bc9a84878ee18486a4b7d68698f625868e9052867a875885ced3ea856969d585325e86848f9194847892e484554d6184408b86842f35f48418d0d183f258eb8395fa12837e504a836a57f882af60f181d3c32f8159c9f08141899c811e155980b06233800a23d0800163fe7f7740317f16c98d7ebd748f7e36f1407e0913087d58310d7cc47f257c51e9927b4e07a07b156958
  | 7, 5 => 0xb4374c41b398956eb30c7f63b2de4f3db1e43c6cb1bad7c1b17be717afc067caafbaf1aeafa095e0aef18a41ae532b4aae500f21ad89a750ad49e34eabfe9dd5abe09f9fabd1ae2faba21d90aafa63baaaab4b85aa706fdcaa1d5a1caa06d6bfa99eacdba964a337a9472e0fa890d603a833fadca75ba966a6f92080a6eefa16a6b27d86a640357ba637c91aa5b70c88a53e5d47a4dddfcfa4c3c76aa48c7509a437b696a30fcab5a231eccca1bba7cca13bc272a11191f4a09a0343a051e0e79fd19a899e2165459d94ea5e9d693aad9c542b6c9ad50d409a757b5a9a5a1d339a552cae9a1ae87b99d39a8b97acbdb19784483497033c9d96e4dc7b95981966
  | 7, 6 => 0xd3cffe8dd3c5372bd3014440d126340dd0808f85d02833bacfd87c68cf765337cf363497ce85770ace143b7dcdf784aecd679067ccf611f9cc731093cc478247cb405243ca3cff01c992ca3bc8894cafc861f688c6adc326c6ac3bd8c639282cc5d24de4c5c05a0ac47709d4c39c7124c2cd0c77c1ae50e5c19d24fac1609695c1498822c11c134cc10e3cb7c047c27ec03691f8bfcc71d9bf40bc43bea24833be6838b1bd816734bcb49530bc57628bbbc864ccbb3418a8bae5d9d9ba7e2584b8bbdcffb88be143b7c2403cb7ae08a2b7abe818b78e6097b777c4cfb7599c14b754e947b655f301b60cddb8b5a4d64fb4e46663b4c678f3b4b41887b4652b0f
  | 7, 7 => 0xf48dc47df3e928d1f264f621f21992a3f1284784f0c94cbff09c7637efd70c9eee5c41c7ee573222ed755617ec5e744eebc13645eba35667eb5b6847eab87239ea86bbddea5f4cd6ea5ac554ea43a18ae9fb2051e92f5526e7a246dae75a83ace6c4b52de580e850e4d7559fe4cb9d88e485ba91e3d9d697e362e40fe270f368e238abade1f6455ae123dac1e11b01c6e0c3e70de02ea024e01c9ac7df752a01deea97d0debad3e1de8d753addc247c4dda7b50cdc9f5b07dc71d6f2dbef145fdb126aabdae8fa02da7d8061da117184d9c529f5d969bdaed9521e35d8c02ba6d7afbafdd79fc674d72631afd70540b3d633f60ad4f9c91cd4d97a80d3e96be5
  | 7, 8 => 0xffd52eb8ff958801fee102d9feda9194fed634b2fd5d2f32fd3cf676fcef2995fcead502fcc17a59fcbb2abefc792c06fc5978d2fbc92630fbb3eaeffb1b8d44faa06856fa0eb0fff9d49f2af9b12052f9494da8f92eead1f7efff24f70633a4f6819ca5f5fe56ccf55246cef494a606
  | 8, 0 => 0x1a80a4a91a512f1a1a017ca419d93785194af0fa17beeb921795e897168f19c115ecdf7b15d5932115c9f8f41526407d14e4c638144d75e413d5d67113753dcd13741cbf12afea6012859ef01212504611f56dd811f2fca410fb98ac0f3fa5900ebf39420e0eabe20e0815b50dd52f760dcb36fc0c6a0e1c0c5d09e50c51f0e90c0d30c80bfe0a830b15f2c70b0609310ab35a530a944c7d0a39349c09d68ccf09b19a3509362f25091c8009090539cd0833f08107db97c8078c230206b831c8068a0226060e483705dedabf0542e9eb053879fc04d9263804c063540449746d0437229603b7b653039fa6b5011ae94c00e490f200e34df10028e6e600274461
  | 8, 1 => 0x378e462f375cae6737599ab236c21e2336b8da2f3674907336703f8936650291360b263135758c3a353ad8eb3517af4534fa3e9534f24128343d60ba32f7a62631caa44b3157935130f8a76830be63352efa42272eaf12402eada9342e5ad0f42e4d59812dc2dfc42dbc729b2d85324f2c76797b2c54b4db2c07c3d52b6edaf12a709c1529c14690298a64c92946da2728c93b4a28c111d3281f543527dc96a027b71d7426e82b01265163082603f20d24ebbc022406283b23d66c0123c8f7f12337f35b22a83ace227957f7209f67771f233dd11ec5cdd51e6c691a1e4a28f41dedaf2f1d29cf891c4f9d401c4397801c21cf931b23c1681aea0a4d1ab270b8
  | 8, 2 => 0x55eec6f455ca6f1f54faa4b653580fea53064a7252d9dbb35288adbf5259d3f65169f3c25148bef550a5f51e4f67b15a4f47666b4d8b8bdc4d654bd94d60ad1d4d1f0d0a4ceeee9e4c976bcf4bc1e32f4b7de2204999d4f848c49ed047b97a1f479eb2bf475dbbe84732c7a14719203d46710d20462e36a1455186bb45189047451304ac44fac76444bce07c43ed5e0843ce3f714328eb0143007ac44273a13c41a5e6104127055140fbaa5140c7e707404f1c0b404bf1994004bb263f96d4a93f2081f13ef803273e95daab3dd5d1c13d5b38783d4653de3d421e443cecc7523c82caf53c72e43a3c5a87423a5d6d8d39d18c613958a0f3394fb8b438e13390
  | 8, 3 => 0x6ce1db266ccba2d86be59fe46bdfc9916b6945db6a971b2969f7689d6992b6f76990f250698745fb696c7d4d6905f1de687be4eb686b79bd6845dcd767fd978d679d2e7c6673a3f36633c4bb661c891c65cf86ba65a9e554658d4dec6589e6d0657e3cb1653f8376650d018564fe0ced640b0b2163e0daa36341849a62e4a824623d59bb61f6fab761cbcfb861ba2ea661aab76f619d587e615fcb7161437d3a611f4c9560e2837260b4fdac5faa0f485f0070025dfdfb1f5df314645d5d45e55cd9d4965ccd19515c4f4d0e5b642e405abc8ed05ab1743c595bcad858d9d417586cdc5d5843cc1457897d185709eed657071c3856f6dacc56d70d6f566fec93
  | 8, 4 => 0x8552cf1785096e75848e7339847d64f584515c628418d0d18335bccb8245fc6c81a96b4a81825f1680f8674380a4cea9805cdfa17fdacc907fd0a08c7f4e6f717edfe1557eb1fcf27e66cd0b7df89e587d7af2fe7c5b23ec7c5139427bf5a68f7be7163e7bc5fc4b7b9511f57b34b1e67a7d51517a73dcc5796de2c778dc266778bbf1df789c2ad6781b5a2d7761408c775fe21d76f5200b76ccd572769239d87610422375835276757993917506df3b748f851c744b2fc67432ac4a73f5bfea73ce2ab673c806ee731551ac723112c2716e180b71246430709f29e06ffb47d66ffad12e6fe334a96fdfd4706ecbe70b6e9f6f316dc9ac696dbc6b376d7021b1
  | 8, 5 => 0xa7451c10a6c36e48a6132c8fa4c972f6a31aba40a250b03aa1f93924a0580e3aa02f27be9f665d639e87d3649e80c2f39e7fde839e6b37349e2ebeaa9d99e6009d7dd3be9d74f3089c5f7a039c2db8489b53d3019af4a6149abe4f199a6fb1559a24df7599e605dd99a889eb9953801d980b9786971576b396d0746a96bfd52d95f6170295beaa3695a5e4029575775e93ed392e936e5d7d92e0a5cc92b76c1d924c0e449222e77090bdf7528f7b7f1a8e6174548dbb17a38d7050208cf9d90f8ca08ee28c564a1f8c2c63ac8bd5dd3d8b313f378a80765f8a5c0031890870db87d44ae6878bfb77873e452386ca8c49867a875885f394f385e9baae85618e77
  | 8, 6 => 0xc404d970c3c94e1ec3b2d527c397ce49c2f82f95c2838668c24a4dcbbf932072bf203be4bf043721beaa9bedbe9151c1be46a967be137c31bd29a123bcb08eaabca76cc7bbfe3380bbec2fc5bb73ec4ebb314856baf6b536bac7e909ba6412eab94a71c2b91526ddb8c5c946b8acea46b7304f88b6c6f64cb6b87180b5f3d32ab55cf615b4ca53c9b4bc9425b3a73663b398956eb36f1e86b359fd8cb2f317fab1c03c6db1b07a29b1835a13b12b8a76b0ba412eb07988ffaec60e88adeac070adb40031ad2b887facade3f4ac905a35ac88f15aabfe9dd5ab8343f3ab2c30bbaa8f5ebaaa83b7faaa179779a9dcb0daa87d0737a81a4110a7b45779a787170b
  | 8, 7 => 0xe1b418c1e11b01c6e04b7191e02ff8c6e0197569dfdc66f4def13f23de2301cdddcd7784dcdb46dbdcae7700db22e5a3da40aaa2da3e4308da3bba91d9ce1a0cd980a4dad962ace9d8a178c2d8a058a1d714b7dfd70629ebd6d9413cd64c5e49d5a17579d58cc4afd56e1b5dd4a1fb70d4950c5cd3360f72d2ef3c3dd2cc32a8d20732cdd1d1994cd1866965d170931fd0cad57cd0a58c92cf539ec1cf2bfc21cf2a06eacee4c0d7ce984a8acdfdc547cd1d64afcd087d4bccb1442eccaea0ebcbf8a2e1cb4cccc0cad798a1c9c5b1c5c93813c2c88e04d1c807aeddc8056c20c7b2b977c78ef939c74fc98cc6961c3bc56e85b2c550af1cc541960cc4fea445
  | 8, 8 => 0xfd7c02acfc481500fbb07c3ffb8c9ad2fb7f6cb6fb10db2cfad91c3efa8ae9a3fa15893bf98822def9305a69f8213c27f7e6f7f4f65a6128f5fca222f589f083f50052a3f4d53b27f4ae1d67f3f7ad9df3e99500f3b5d1abf3481209f2a17b2cf2355aabf1c13b9ff1b3c92ff1585dc2f11ca230f110d2ecf0cb414af0ca0198f08bbb4af023cf4bf02010b5efa22a00ef56e089ed4cb68ced407379ec49cb77eb9a0147ea6b2033ea5ac554ea52f08fea35130de9c11186e9b0e5b2e98d012ee90c618ae8083267e7919837e7484ecae682d354e6004226e5b9d19ce5b3348ae591dc4ae4f1973be48b24f7e39c45fae2a438f4e2699555e1f7d916e1daa23b
  | 8, 9 => 0xff4ee851ff42f187fdcbb131fdae81a5
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4cd087d4bc2f82f95b2f317faac905a35aa1797799222e7707b9511f56992b6f7475dbbe83f2081f1343d60ba2eaf1240227957f719d937850542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x3288090080000002ca2024039410480c000000200000001000000040000000f2820901e5041203ca08240600000003288090080000003
  | 7, 0 => 0xc202000000040000002000000040002420200000004000a08180000005000000080030041c000508080000003000000020021041c000a080800000050001420e0000001400070808001410700000002000000200000002000000010000000c0004840c0000001800000030000000a0001841c000a08180084101
  | 7, 1 => 0x1c20e0010440c0005081800000060000000e00000018000000400000007000282060000001400a0080800000010001c2020000840c000b081801401030008220e0000001400000018000210300000004000000140007080800000000000000a0010441c00000018000e1030002820e0000000c000000180000003
  | 7, 2 => 0x28206000384040009081800061030000000e0005841c0003081800141010002c2060010440c000108380000002000000020000001400090808000e1070000c2020000001400070808000e103000142060004840c00000030001610700000006000504040042080800000030000000e00000004000b08080000004
  | 7, 3 => 0x2420600000014000000000006103000142060000001c0000002800000030001c2020030041c000000300012101000242020000840c000000100041103000042020000001400000028004110300000006000000040005080800061010018020e000000180020883800000050000000c0003840c000708180014103
  | 7, 4 => 0x600008404002088380000007000000060000000c0000003800161010000000a000000140000000000121010002c2060050040c000000300000002000000060005040c000000300014107000000020010441c000000180012103000822060010440c000a080800000000002c2060010440c000000280000002
  | 7, 5 => 0x28020e000504040000002800161010018020e0000001800050808001210300202202000000080000002800121070000000a0000000400208838000000600000002004044040000000800000070000000c000504040000001800000030001c2020005040c008488180101101000242060000001c000108380000001
  | 7, 6 => 0x282020000001c000000380000007000042020004840c0000003000000010000000e0000001c0000000000141070000000e0000000c00010808000e1070000000a0000001c0005081e510120100000002000000040000002000000050001c202000000140005083800000070001c20e00048404000000400000005
  | 7, 7 => 0x20000001800208818000000500000004000000080005081800000030002c20e0003841c0000002800141010000000200000020000000380014101000000020005040c0000002800000060002c202000000040080880800000040000420600000014000000180002103000282020010440c000000080016103
  | 7, 8 => 0x600000018000a081800121030001c2060004840c00070818000000100024202000000040000000800121070000000e0005040c000308380006101000142020005041c0001081800061030000000600000014000508180000001000142060000001c0009083800c81070002420600050404000508080105107
  | 7, 9 => 0x60005040c0000000000021010002c2020002840400000020000000100000006000000140000000001011010000000c000000140000000800000050000000a0000000c0000002800000000000000600000004000000280000004002022020000000c0000004000141010001c2020040440400000030000a107
  | 7, 10 => 0x20220200048404000000180016101000000060000000c000000380000007000282060001840c0084883800000030000420200000014002088180000005000282060000001400a0080800000050002c20e0000840c0020883800000080002c2060005840c00a0081800000050001c2060005041c008088080000001
  | 7, 11 => 0x282060000000400000018000210300000002000000140001080800c01070000000000000010000a083800000050000000c00210404000b081800000010000000e000504040080883800021070000000e0000840c00000010000a1010000c2060005041f282090180000005002022020005040c000b0818000e103
  | 7, 12 => 0x4202000000040000000800000020000000a00058404008088380000005000282020001841c000b08180000005000000060000002000000008000e1070000000c0005040c0020883800021010028020e0000001800000030000000500000008000504040001081800000060001c2020000000c0000000000c8107
  | 7, 13 => 0x822060040441c0000002801051070000c20200018404000000080014103000000040005040c0005080800021030002c2020005040c0007081800000040000000a0000000c00000038001410100004206000000040007081800021070000000e0000000c0000001800411030000c2060040440400000020000a107
  | 7, 14 => 0x2c206000084040007083800000010000000a00048404000b08080000005000242060000001400030818000e1030002c2020002841c000b0818000e1010000000a0001840c00000030000e1030002c20e0002840c0080883800061070001420200000008000b083800000050000c20200000014008288380000001
  | 7, 15 => 0x2c2060000841c000b0838001210300000000000084040000003000161030000420e0000000c000b0808000a1030000000a000000000000002800000010001c2020021041c000000180000005000000060000840c000000280000004000822060042441c0000002000061010001c20600058404000000300000005
  | 7, 16 => 0x2420e0003840c0003080800000010020a20e00000004000000100000005000000060000001a128290380016103000242060002840c000000380000002000242020032041c000a080800000030020a20e0000840c0000002800000060000000e0005040c000000300012101
  | 8, 0 => 0x2000484040000001800121030000000600000004000108080000007000000060000000c008088080000003000000020000001c00000010000000100014202000504040000003800000030000000a00000004000000380000001000000040000001c0000001800121010000000e0000001400010818000a107
  | 8, 1 => 0x60025441c0060083800000030000000c0003841c00000008000e1030002c20e00000014000000100000001000000000000000c0000001800000050002c2020001840c000000300014103000000020000001c0000001800000010000000e00000014000000380000001000000020010441c000000200000007
  | 8, 2 => 0x60004840c0000002800000070000000800000004000000280000003000000020005041c0080883800161030000000a0002840c000000080000006000000020000001c00000038000a1010000000c0000001c0020881801011010000000e00000020000b08080000007002022020000001c000000180014107
  | 8, 3 => 0x200000014000a08080000003000042020000001c0009083800161010002c20e000000140000002800021030008220e0000001c0000000800000070000000c00000018000000180000003000000020000001c000a083800000070000420200000004000000280000001000282020005840c000000100000006
  | 8, 4 => 0x20220e0000001c000000280000003000000020000000400000038000210300000002000000040000003800000050001c20e0000000400000018001410700000002000000140000003800000030000000e000000040000003000000010000000e0000000c0000000800000070000000600000018000000180002101
  | 8, 5 => 0xa000000040003081800000030000000a000000180003080800000030000000e0040441c000000280041107000142020000001c00000018000000300014202000000040007083800000040001c206000000140000001800000010000c2060000001c0000000800061010000000200000020000000380000001
  | 8, 6 => 0x40000000c000a08380101101000000080000000c0000003000161030001c20200000014000a081800021070002420e00000018000000200000003000000060003840c0000003800061010001c20e0000001800000018000e1030000000a00038404006408380002103000000020000001c008088080000001
  | 8, 7 => 0xc00000008000000380002107000142060041441c0080883800000070000c2060000001c000000300000003000000060000001c0000000800000070000000e0000001400000018000000600082206000000180000001000000080000000c00000018000b080800000070000000200000004008288380016101
  | 8, 8 => 0x6000584040000003800000030000000c000484040082883800000010001420e000000140003080800000060000000a00000004000000380000001000282060000001c000000180006107000042020004840c0000000800000030000000a0000001c0000000800000030002c2060000001c00000028000e103
  | 8, 9 => 0xa0000001c0001083800000050000000a00000004000b0818000a1070000000c00000008000708080000001000000060000001000090808000000300000006000000040003083800000050000000200000004000108080000003000000060042441c00000018000e101000000020000001c000908380000003
  | 8, 10 => 0xc00000018000000080000006000000020000000800000008000a101000000060000001c000000080105107000000060000000400000018000000200000006000000140080883800161070000000600000020000a083800000070001420200000004000000080000005000000060000000c000000080000006
  | 8, 11 => 0x60000841c0009081800141070000000a0005040400030808000a1030000000c0000001c000000080000003000000100000001c0000001800161010002420e0000000c0000000800000010000000a0002841c0020881800000060000000e000484040000003800000030002c20e0001841c000000280000002
  | 8, 12 => 0x400000010008088380000003000000020004840c0000003000000010000000a0041441c0000001800000070002c20e0000001c0000001800000080001420600000014002088380000007000822060000000c000000300014101000000060000000c00000008000e1010002c2020010440c000708080000007
  | 8, 13 => 0x60000001c00000018000000300000006000000140005081800000010000000a0000001c0000002800000030000001000000004000508380041103000000060000000c00000030000000600028206000000200000003000000070000c20e000000180001081800000020000000e0000000c000000380000007
  | 8, 14 => 0xa00000004002088380000000000000100003841c00010838000e1030020220e0000000c0000001800000030000000600000004008088080000007000000020001840c0000000801091030000000000048404000000280012103000000020000001c000000180000005000000020010441c000a08080000001
  | 8, 15 => 0xc00000004000000280000006000000040000000c000000280000003000000020003841c00030808000a1010020a20e0000001c000000400000005000000080000000400000028000a107000000020000000c0001083800000030000000200404404000908080000002000000080000001c000b08380000001
  | 8, 16 => 0xa00008404000a081801011010002420e0003840400000008000000300000008000000140000001800000070008220e0000841c0000001000000060000000c0000000c0003080800021010000000200000004000508380000008000000060005840c0000003800000060000000a00038404000000080006107
  | 8, 17 => 0x282060001841c0000000800121070002c20e000000040000000800000010000000200000004000000300000003000000060000001800000038000e1070000000200000014008288380002103000282020000000400000008000000300000002000504040000003800000030000000200000014000000380000001
  | 8, 18 => 0x20000001800000008000a101
  | 9, 0 => 0x8000000100000006000000040000001800000010000000e000000040000003800000030000000e0000001c0000000800000010000000e0000001c000000180000003
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_91 roots_91 6 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 2 => checkCutEntry dom_117 roots_117 6 s ws hint
  | 3 => checkCutEntry dom_95 roots_95 8 s ws hint
  | 4 => checkCutEntry dom_113 roots_113 5 s ws hint
  | 5 => checkCutEntry dom_126 roots_126 7 s ws hint
  | 6 => checkCutEntry dom_119 roots_119 7 s ws hint
  | 7 => checkCutEntry dom_123 roots_123 8 s ws hint
  | 8 => checkCutEntry dom_115 roots_115 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_91 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_113 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 68 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 68 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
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
private theorem z7_576 : ∀ i, 576 ≤ i → i < 578 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 576 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 578 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272))))) (range_split (range_split (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416)))) (range_split (range_split (range_split z7_432 z7_448) (range_split z7_464 (range_split z7_480 z7_496))) (range_split (range_split z7_512 z7_528) (range_split z7_544 (range_split z7_560 z7_576))))))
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
private theorem z8_560 : ∀ i, 560 ≤ i → i < 574 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 560 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 574 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)) (range_split (range_split z8_208 z8_224) (range_split z8_240 (range_split z8_256 z8_272))))) (range_split (range_split (range_split (range_split z8_288 z8_304) (range_split z8_320 z8_336)) (range_split (range_split z8_352 z8_368) (range_split z8_384 (range_split z8_400 z8_416)))) (range_split (range_split (range_split z8_432 z8_448) (range_split z8_464 z8_480)) (range_split (range_split z8_496 z8_512) (range_split z8_528 (range_split z8_544 z8_560))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 43 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 11 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 43 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920608412197032210069698179072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [8, 13]⟩, ⟨.or, [3, 11]⟩, ⟨.and, [2, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_100108__k11_aux

theorem PEqualNP.Outside.V_meta_100108__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920608412197032210069698179072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920608412197032210069698179072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100108__k11_aux.upper, PEqualNP.Outside.V_meta_100108__k11_aux.lower⟩
