import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100607__k11_aux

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

def dom_92 : Nat := 0x111111110000000011111111
def goal_92 : Nat := 0xfff00000fff00000f0000000f0000000fff00000fff00000f0000000f0000000
def roots_92 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_120 : Nat := 0x1010101010101010101010101010101
def goal_120 : Nat := 0xffffffffff000000ff00000000000000ffffffffff000000ff00000000000000
def roots_120 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffffffff00000ff000000f0000000fffffffffff00000ff000000f0000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xff808080f0000000ff808080f0000000ff808080f0000000ff808080f0000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xfffffffff0f000008080808000000000fffffffff0f000008080808000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffff00000ff808080f0000000fffffffffff00000ff808080f0000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_92
def pairsG : List (Nat × Nat) := [(12, 28), (20, 28), (20, 84), (24, 28), (24, 88), (68, 84), (72, 88), (76, 92), (80, 84), (80, 88)]
def r1sG : List Nat := [12, 20, 20, 24, 24, 68, 72, 76, 80, 80]
def r2sG : List Nat := [28, 28, 84, 28, 88, 84, 88, 92, 84, 88]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [26475526378524]
def xsM : List Nat := roots_92.map (· &&& dom_92)
def goalM : Nat := goal_92 &&& dom_92
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x6fe31625
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x888800000000000088880004400440000000000440044020202020000000002020202111111110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 93 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc78d929fe0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffedb6bff4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_92 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_92 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_92 == dom_92) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_92 goalM u ys) : RunD dom_92 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_92 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_92 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_92 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_92 roots_92 goal_92 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_92 goal_92 := by
    have h0 : isConstB dom_92 goal_92 = false := by decide +kernel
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

end S_92

theorem low_92 : Lower dom_92 roots_92 goal_92 5 := S_92.noCircuit

namespace S_120
def pairsG : List (Nat × Nat) := [(24, 56), (24, 88), (32, 96), (40, 56), (40, 104), (48, 56), (48, 112), (64, 96), (72, 88), (72, 104), (80, 88), (80, 112)]
def r1sG : List Nat := [24, 24, 32, 40, 40, 48, 48, 64, 72, 72, 80, 80]
def r2sG : List Nat := [56, 88, 96, 56, 104, 56, 112, 96, 88, 104, 88, 112]
def mpG : Nat := 0xfff
def pool6G : List Nat := [79337044326496]
def xsM : List Nat := roots_120.map (· &&& dom_120)
def goalM : Nat := goal_120 &&& dom_120
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6f7a5f78
  | 4, 0 => 0x3ba6780b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x10100000101000001010000010100008000800080008000800080008000804040404000000000404040400000002000000020000000200000002000001010101010101010000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x5184
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 121 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc6331b07c003f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd6b73bafd52bfd6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_120 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_120 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_120 == dom_120) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_120 goalM u ys) : RunD dom_120 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_120 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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
  scr dom_120 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_120 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_120 roots_120 goal_120 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_120 goal_120 := by
    have h0 : isConstB dom_120 goal_120 = false := by decide +kernel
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

end S_120

theorem low_120 : Lower dom_120 roots_120 goal_120 5 := S_120.noCircuit

namespace S_124
def pairsG : List (Nat × Nat) := [(12, 28), (20, 28), (20, 84), (24, 28), (24, 56), (24, 88), (32, 96), (36, 100), (40, 56), (40, 104), (44, 60), (44, 108), (48, 56), (48, 112), (52, 60), (52, 116), (64, 96), (68, 84), (68, 100), (72, 88), (72, 104), (76, 92), (76, 108), (80, 84), (80, 88), (80, 112)]
def r1sG : List Nat := [12, 20, 20, 24, 24, 24, 32, 36, 40, 40, 44, 44, 48, 48, 52, 52, 64, 68, 68, 72, 72, 76, 76, 80, 80, 80]
def r2sG : List Nat := [28, 28, 84, 28, 56, 88, 96, 100, 56, 104, 60, 108, 56, 112, 60, 116, 96, 84, 100, 88, 104, 92, 108, 84, 88, 112]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [26612965331996, 83752270706784, 83786962067540]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 5 => 4
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x965ff8fb883076ed6946ba642dd146e5
  | 6, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x888888888888888c40044004400440044004400440044000220022002200220022002200220023111111100000000111111110000000088880000888800008888000088880004400000044000000440000004400000202020202020202020202020202020211111111111111110000000000000000
  | 0, 1 => 0x1111000011110000111100001111
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x461805743615431505432105
  | 6, 0, 0 => 0x436105
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 125 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3fffc780f39e1fc31800ffc0e03c0f800003819b321fff0000
  | 0, 1 => 0x7f0fc1
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1546d785f3ba1e831255ffd0eabd4fd28553b39b323fffaae4
  | 0, 1 => 0x550ac0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 9 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 9 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 9 then wireAt i else 0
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
  | 4 => 1
  | 5 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf477b17d
  | 5, 0 => 0xf6561b01dda2075ab2968124966cf63a0db77178
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x40100
  | 5, 0 => 0x10000000000000080000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 1 => checkCutEntry dom_92 roots_92 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 19 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_92 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_124 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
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
  scr dom_124 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_124 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_124 roots_124 goal_124 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_124 goal_124 := by
    have h0 : isConstB dom_124 goal_124 = false := by decide +kernel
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

end S_124

theorem low_124 : Lower dom_124 roots_124 goal_124 7 := S_124.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(7, 39), (12, 28), (13, 29), (14, 30), (15, 31), (15, 47), (20, 28), (21, 29), (22, 30), (23, 31), (23, 55), (24, 28), (24, 56), (25, 29), (25, 57), (26, 30), (26, 58), (27, 31), (27, 59), (35, 39), (37, 39), (38, 39), (40, 56), (41, 57), (42, 58), (43, 47), (43, 59), (44, 60), (45, 47), (45, 61), (46, 47), (46, 62), (48, 56), (49, 57), (50, 58), (51, 55), (51, 59), (52, 60), (53, 55), (53, 61), (54, 55), (54, 62)]
def r1sG : List Nat := [7, 12, 13, 14, 15, 15, 20, 21, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 35, 37, 38, 40, 41, 42, 43, 43, 44, 45, 45, 46, 46, 48, 49, 50, 51, 51, 52, 53, 53, 54, 54]
def r2sG : List Nat := [39, 28, 29, 30, 31, 47, 28, 29, 30, 31, 55, 28, 56, 29, 57, 30, 58, 31, 59, 39, 39, 39, 56, 57, 58, 47, 59, 60, 47, 61, 47, 62, 56, 57, 58, 55, 59, 60, 55, 61, 55, 62]
def mpG : Nat := 0x3ffffffffff
def pool6G : List Nat := [29751962449948, 47395218332728, 29786456406044]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 1
  | 5 => 2
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x4aa398bc
  | 5, 0 => 0xf61e82b4be1564d1
  | 6, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccccccccccccccccaaaaaaaaaaaaaaaaffff0000ffff0000ff00ff00ff00ff00ffffffff00000000ff000000ff000000f0f0f0f0f0f0f0f08888888888888888
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x1a3f2bb085
  | 6, 0, 0 => 0x1d87e6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc731cbe1ce4da369e66b5ffc001fff0000ffc7f83efffffe00000000007f800f83e0c01ffc18060e0631
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd735cfe1ce5da76be66b5ffeb71fff7ab7ffc7fbfeffffff55086b7adc7fbdefa3e8eabffd58563e0631
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 42 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 42 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 8 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 8 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 8 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 8 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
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

end S_63

theorem low_63 : Lower dom_63 roots_63 goal_63 7 := S_63.noCircuit

namespace S_119
def pairsG : List (Nat × Nat) := [(7, 39), (20, 84), (21, 85), (22, 86), (23, 55), (23, 87), (32, 96), (33, 97), (34, 98), (35, 39), (35, 99), (36, 100), (37, 39), (37, 101), (38, 39), (38, 102), (48, 112), (49, 113), (50, 114), (51, 55), (51, 115), (52, 116), (53, 55), (53, 117), (54, 55), (54, 118), (64, 96), (65, 97), (66, 98), (67, 99), (68, 84), (68, 100), (69, 85), (69, 101), (70, 86), (70, 102), (71, 87), (71, 103), (80, 84), (80, 112), (81, 85), (81, 113), (82, 86), (82, 114), (83, 87), (83, 115)]
def r1sG : List Nat := [7, 20, 21, 22, 23, 23, 32, 33, 34, 35, 35, 36, 37, 37, 38, 38, 48, 49, 50, 51, 51, 52, 53, 53, 54, 54, 64, 65, 66, 67, 68, 68, 69, 69, 70, 70, 71, 71, 80, 80, 81, 81, 82, 82, 83, 83]
def r2sG : List Nat := [39, 84, 85, 86, 55, 87, 96, 97, 98, 39, 99, 100, 39, 101, 39, 102, 112, 113, 114, 55, 115, 116, 55, 117, 55, 118, 96, 97, 98, 99, 84, 100, 85, 101, 86, 102, 87, 103, 84, 112, 85, 113, 86, 114, 87, 115]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [78284757357664, 91359107571796, 56175275302951]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf0b9dfc4
  | 6, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00cc00cc00cc00cc00cc00ccaa00aa00aa00aa00aa00aa00aa00aaff00ff0000000000ff00ff00000000ff000000ff000000ff000000ff0000f000f000f000f000f000f000f000f0880088008800880088008800880088ff00ff00ff00ff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x235a86
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3c3c331cc739cccca368dad400003ffffc0ff000ffc00f803fc3e0f83fc0c0806018c7ffffc000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3c3c335cd739cccca769dad6aaabfffffd1ff550ffc00f957fc3e8fa3fc0c0856158c7ffffeb7adee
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_119 == dom_119) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_119 goal_119 := by
    have h0 : isConstB dom_119 goal_119 = false := by decide +kernel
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

end S_119

theorem low_119 : Lower dom_119 roots_119 goal_119 7 := S_119.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(7, 39), (12, 28), (13, 29), (14, 30), (15, 31), (15, 47), (20, 28), (20, 84), (21, 29), (21, 85), (22, 30), (22, 86), (23, 31), (23, 55), (23, 87), (24, 28), (24, 56), (24, 88), (25, 29), (25, 57), (25, 89), (26, 30), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (32, 96), (33, 97), (34, 98), (35, 39), (35, 99), (36, 100), (37, 39), (37, 101), (38, 39), (38, 102), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (44, 60), (44, 108), (45, 47), (45, 61), (45, 109), (46, 47), (46, 62), (46, 110), (48, 56), (48, 112), (49, 57), (49, 113), (50, 58), (50, 114), (51, 55), (51, 59), (51, 115), (52, 60), (52, 116), (53, 55), (53, 61), (53, 117), (54, 55), (54, 62), (54, 118), (64, 96), (65, 97), (66, 98), (67, 99), (68, 84), (68, 100), (69, 85), (69, 101), (70, 86), (70, 102), (71, 87), (71, 103), (72, 88), (72, 104), (73, 89), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 84), (80, 88), (80, 112), (81, 85), (81, 89), (81, 113), (82, 86), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115)]
def r1sG : List Nat := [7, 12, 13, 14, 15, 15, 20, 20, 21, 21, 22, 22, 23, 23, 23, 24, 24, 24, 25, 25, 25, 26, 26, 26, 27, 27, 27, 32, 33, 34, 35, 35, 36, 37, 37, 38, 38, 40, 40, 41, 41, 42, 42, 43, 43, 43, 44, 44, 45, 45, 45, 46, 46, 46, 48, 48, 49, 49, 50, 50, 51, 51, 51, 52, 52, 53, 53, 53, 54, 54, 54, 64, 65, 66, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 80, 81, 81, 81, 82, 82, 82, 83, 83, 83]
def r2sG : List Nat := [39, 28, 29, 30, 31, 47, 28, 84, 29, 85, 30, 86, 31, 55, 87, 28, 56, 88, 29, 57, 89, 30, 58, 90, 31, 59, 91, 96, 97, 98, 39, 99, 100, 39, 101, 39, 102, 56, 104, 57, 105, 58, 106, 47, 59, 107, 60, 108, 47, 61, 109, 47, 62, 110, 56, 112, 57, 113, 58, 114, 55, 59, 115, 60, 116, 55, 61, 117, 55, 62, 118, 96, 97, 98, 99, 84, 100, 85, 101, 86, 102, 87, 103, 88, 104, 89, 105, 90, 106, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111, 84, 88, 112, 85, 89, 113, 86, 90, 114, 87, 91, 115]
def mpG : Nat := 0x7fffffffffffffffffffffffffff
def pool6G : List Nat := [29786996495388, 47618761177184, 77198133634912, 27681789454108, 56192455434296, 91375820610648, 27716283475740, 58614175522900, 47378240904231, 47396292074552, 91487956590676, 30026873200728, 84856060454752, 28785595983644, 91358708112468, 58390468828216, 30027514663964, 47618693998432, 49817784432679, 47396295303224, 30026840881180, 84856127830880, 91599491512404, 49818723967015, 91617279107168, 25628528621652, 25387940128608, 29786996495416, 49664105141287, 47618759072807, 85959934294368, 59713655431252, 80440830940256, 30026840349784, 25628843466836]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 88
  | 6 => 896
  | 7 => 1343
  | 8 => 566
  | 9 => 43
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xc868aa11c2424834c1567888c14ccda5b9b015fbb7c3f25ab6ded1fdb548ce82b53a230fb5129d85acee9d24a7da800f9f7487f59ec1a55398832db497a0a1c7963dca6b9527c3fd93e9123d9296878d8fd1ddf58c9bed9f8c5839988c57f01a8a3ab3fa86cb3a83849fa8197da3c04e76c599ed74b808a17453d00573df356169a9e0ce654be5e160c69acf5d8c53c559eec8cd4f7456b14ed964394dbfc491494d877346bf9b6b43cb8b2b3d4fa3123c1fe02137a813e031e142462d728a0e2d39b4072d2c49d224116f5523e59b9d193bcffe18dbb75f17ec95d51706af5115cbb8e6118e92c1114adeba0b40840b0b22a92a07654af805480ed8030cc2c6
  | 5, 1 => 0xfd459783fbb83f0ffa09d264f8d1da83f3b3fd74f352e141ed1edb4dea30e360e85c9a7de5b93ff1de843413dd532162d897fcf4d7597bdbd56c93d7d4fc23abd296ff63d183f774d149154acfdbe984cfc6f306cdba1eb2cb0f9670c9a71f0e
  | 6, 0 => 0xd08e5b00cfb0c270cf48d000cd63c870c822aba0c583ac40c3f692d0bfc75700becc5ab0b8c2e880b8b219e0b73e7290b4bc0240b02508c09b891390995cd9b095287b808c6da1708c13ea208842f72084ea62c08442f1107dc9dab07c8f032079234c5078d83540749266107235a9306ff99a806b28a0d06ae436306589d0806366b8c0603261805e0758b05b8c8d405a2b927059d3dee059be65d056c0e760509441104f7524704c62b46043f70d203f4838e03d0530a0391b558037177e703497844033a1cb802e96a7402d69ca502c804d902bf9df502b23aed029c5872028910bc024113da0210edbb01e771a301dd052301b316ea015a5a730047a1f4
  | 6, 1 => 0x1ba9dc6a1ba1e3591ba1b8451b43dbcb1b03a3331ac95f001a89f1f21a3c22a319bfbbd019b36bb2190f135e18f2ea8c18dbb75f18bb53b918a5dd08189c37bf188d9ff31861f38c183e792817f6bf5a17f07a071751efce16e0b8ec16cc0cac16b62c45168a265116341b3015a2072c159c58b2157a35251533346e15181690150f53791509c73714eb225214e822d414c3a56814891132143d927313f18cfe13bb09c413a863f512e3c1e412b62a7c1273cb66124d1fcd11d50769118c6f411189a453117b6eb2116b32931147f98c10d11ae71099bfb8108faf451066f920103602e40fb1ac610f73af8e0f41b4830f24edd60ef0eced0e85ff850d3d95ec
  | 6, 2 => 0x2d6ea3ec2d607c2e2d5e20ca2caabde22c762c5f2c6bfcaa2be08b252b5b05132b0421482ae4568f2aa2ddd82a253b2029d8659029a1526f298e5f1a298b476b292dc3e628cf78a728cc91892852518128283ff427e0e1ab277f9f6327741eba2772929926f5830826ef9f8d267565bc267558af263e693325ea526725cfdd1f25b0ed9f2523dd922503bd7424fe15e92490ac8523b0827823aca4ff238a941f231c5b412307e4ce22ae5f442297332c228b0a6d2247c5d4221aca972191c7fd2165b4d42105d0f020d60d7a20ae24a62033376c20218042200bae6a1f42f7941e5979c21dda248b1dd48cf31dc566a71ceb47171ccfec181c5fac421c3ce671
  | 6, 3 => 0x3d0a24ad3cac0f933c4623a73b690aea3b20557e3ac3b1033a9b011b3a530c3c3a3ec73a3a1f96d039e16d2a38de388038c53095389a84793897c6ec37fa15403793dbf9376ca7b0375730ff3701c37136fbe88136f93e4a36cb92743630667d360aad8835d56ba835becfe0357325b3350892ae34277b89340f070c332448fc330b258032dac52a324b9f3c324a02a832132bd231c8773d319fb393316f778431677e73313457f03128eafb30e1f2fa30e0dc2230b6770230962a0430960ceb308a47ba30754828305865b13029e6c42fea24322f9a6f3f2f497d6f2f06dd872e675e5b2e2df73b2e2503852e0414422df728ae2df69c0c2de35e492dc9c850
  | 6, 4 => 0x4cea54d94cc88b5f4c989f874c747e6b4c5cd4a44c3e2bf54c1c492c4bff55b84bdd9dc94b9d4d334b8fc6f84b846afa4b7f03dc4b6013fd4b5c11d94b445ca64aa3a8604a219f004a03334049d4a2264955d55f494bada348d0c09a489e565947df17dd478c6b6c4710c32f4703a5784667ea4d465afdc9461e00cb45f4bb174561e49a4479b7cb443d782b4437465c442402a343fb3d2343bc372643af69e0438d4fa34305c294426aa992426098d9413d9e17413c5e6440cc1e8e40a1dcf640364f76402b5d1e400e2a913ff9e58f3fb62b403fa7a1a63fa4a2283eefdd4e3ea26c4a3e8a16ef3e7560ad3de5acac3dbb786a3db236bf3d9e10403d27c605
  | 6, 5 => 0x5f379d4c5f09eb7b5e6d22225de0ae515ddec2b35db6b0625d5d4f485d54d30f5d31a2e15cd9f7a75b5fbfda5b09914b5ae666185a56ee935a17fa765a0355d35a02e3c359b6a24e599ed12b59927c18597504fa5930e805591270ca58ef526358d0eac758c4698458780ac1584d005f5833980a580c350657f7e76b57b0c8bf5776848c573b5d8256f2029d56d2f9e656cb1dac569d0a79566ee55e5624480b55a0ca3c556d3cc055696f0d5454f8f65447c6bf5447c56e53e4b9205355aeda532e25d852d2be7d5285f1e5527297dc51f681f051cabb7c517fe7f550bcc9b5501a241d4fe5abe74fae50b84f7313a14ec4bd3f4ea906c14dbfb05a4d4789c1
  | 6, 6 => 0x763f26d976372dc875faf41575a2416d756cf263745ed5d2742dc26973ee95fc7309f0ee72d4cf8e72d3c3977295444171d6a3af71ad894771993af87185d2af70ff57cf70ac0132707c0f736feb76286fb7ec0a6f1561b66ecfe9e56d4729e06d11b1346ce6535c6ccdfd2d6ccc97c96c89b3496c62a5936c5f97066c5dbd576c33b0bf6bf8ddb86bf18c306be985596a4a04436a45cb0a6a2fd8196a0d61d968b04b3167f5e2da677234e067314f1e66fd63d566f5fce366f36dfb66d9c7976514ecda645fbd13641ace3e63bcdfd063735a60632ddc05630ff6d762ccc5a262af7e14629515fc61f71ba2619f9b6d61477af360ec3c3c606e9b76603d2902
  | 6, 7 => 0x8bf362358bccd24c8b86bba58b774fdd89c73af489ae7b048955b5918906f5b188c341aa88b3c3e9888be67b885cfef887e5519a86d8defd869fc01e860c0db985ea754685d9938985996bb7853291cb85125aa1836f74df834bd75c83097fb383082355830410ba82f2654e82a1e0a38283f0ce81f7dcd681cb7e2f81adcfe5814669f3813e9402813e6e8c811dc0a8810ab02b8050ef64801959b77fde4d627f3a7fb57f11784a7f0015377efe8c727dc087247d6dd4327d09f3a67c614d277c1758707be375b17b4f91d67aa083e37a4d05da79d84203799328d279813c9378cb478678c1e94478b437ba7855bc1077a6d42d76d53c3e76c6414676bbd50c
  | 6, 8 => 0x9924a84b98d201c5988995fa9886f84498141d8e97d9411c978a7c819755e5939748290a9745691196eb1cae96db6e16969a40e3964fee82963a742695b4d9ff9578a80b955322f4953be236950daddc94ec576d9476b799945f048594413746942ec9cb940e80e793e9123d93a28112936989f69354134593246f1b929a8489928f5faf92465f769185178e91646282915eb73c913270be91204fc190963f2590541a4f9040450c90242fac8f8602248f70bfcc8f6f58088f46d7ad8f17f2528ebb99448eb336d88ea4517b8e18ffa18dd98fcf8da06fef8d74f95a8d6460b98cf978fa8cf420e38cdb9e198cd9bcaf8cd4415a8c88c9908c5c1ac18c0e682a
  | 6, 9 => 0xac3fb224ac264234abef4dd8abe28e2dabd6af28ab8ed197ab38976dab1aa21cab0d6eb8aab1f287a9f7b3aca9a49932a99f0417a987e264a97731d9a9301253a8a39e10a87b7224a82a5386a80c5707a7b849a8a7aed9d4a77495a1a7489722a71dcc7ba70e52efa6878e5fa5fafd68a5ca6444a58a32f4a4de3c58a44abfaea445d683a3fb9caca3dbfa23a3c82315a36d02ada25a8c61a221b5dba191bb92a182c09aa1585cd3a0e4bf199ff648559fbc04229f820e749f7642649f1b55269ed866b49ecdf5019ea610d49e5c01d79e44b44f9cac30cc9c55ba4c9c3ffe3a9c1962c59c0b0cd79bc0c8f89b8443b79ae16da99a94ac4e9a3cec15992f74a1
  | 6, 10 => 0xbd16b657bd0d520dbce36795bcb79ea9bc8aab1ebc20e1d6bc03e232bbb49b56bb893212baf2d73ebabc60cebaa81bccba26ed81b96108cfb92e8527b9051a83b8a2cd86b820e00db7d5fc42b7a47ee3b76b3982b75756acb7485bb4b6ce9da1b67baa8ab5d6ea2cb5bb0340b5b42787b5960ed5b58cc20db571e740b56f980bb501a76ab48dd6aab39b2769b39545feb37366d2b2e33df4b2d49eb4b2883cafb25bad65b21b5566b1e9608eb1e16089b19dac82b18a59b9b15c3f72b13254e8b1080a7eb0c88d0dafbb93ceafa73a32af23a053af0fa23aaf089259aedd112eaeb3fe61ae2bf433adaee4a2ad55a572acd808bcac6a4f39ac51c3e6ac4c645d
  | 6, 11 => 0xd42d047ed3eba464d3464033d2e38b21d2de7b90d2c8d65bd29ff1b8d1e67cf0d1b39a74d17e08e8d1511f7bd12d4ba0d092b480d04f0079d017a54acfe3a8dfcf61f937cecd35e8ce987977ce5b68adcd08c094cd0673a3ccc4d28fcc4c0126cc329a13cbde59fccb4da2ebcb31382fcae76039caa40039ca8be0ddca82928ac979098cc9427fbbc82480c8c74b86d3c6fc7d8ec6c78c2bc68e2827c685a49bc4dc3a0fc4590881c3f18f4dc3e1279fc3747fbcc22fea53c1bef96cc1a79c02c118535ac1157147c10c6dd6c0de1bf5c0d309d2c07bef13c035275fbff96144bf9e0335bf2e866cbf089801bee9b4dcbe26094abe109299bdadcebabd52a125
  | 6, 12 => 0xe8857db3e7c33b3ae79bd5d1e7754e3fe7463a1fe70fad9be704dad0e614d74fe5c6997de578e022e5649b20e538425ce47fded5e45e1491e420ff04e41e8176e3eb047be3d3ca77e32bb12ce2dcb415e2927b96e27f8fbee0ffbbbae0bc0c54e02e6694dfcbe82edf707a39df561562df4548b4df2cc632defdd892de7480e9de2fe626dd9eca22dd4b1b42dcc218a8dcc17b85dc8d2745dc789bd6dc6fb0d6dc5a2bd6dbe2d933db81c717db69e5c3dadac116da30ca5dda10c9d9d9a6c2b9d9226193d91d74d6d89a2457d88cf8f0d834dbfdd81a1d51d7dfd91ed7cd870ad7c5639fd6d208f0d69f0d81d691beacd6752535d530a2e0d4b43300d4aaa866
  | 6, 13 => 0xfff226b1ffbea347fee12d4afe7d3c25fdce4f5cfd9e1b01fd93ff94fd047fa0fc501e19fc270601fc180b09fbb8e668fb9f3c1efb3e7b3cfb2a363afb0b7fcdfa6bab39fa419695fa0ec7a0f9b09f95f85816b0f758ff01f6eb04bbf66be7acf622a452f57bf2cff5729ef5f4867840f3f58140f2c7daf9f21fc6f0f15fbe61f15d942af12fe666f121d3e3f113886ef0ed5d16f0c86c85ef81a1dceef85329ee7784f6ee6843b8ee68141bee162806ed81f9d4ed543c15ece9c096ec7b78c0ec64a89bec1c0715ebb7a7bfeb70bc3eeb665040eb62d5bdeb3994abea79ce1ae9c60cdde991edf3e8fd5df0e8af397be8a4789ee89c7364e897d26ae88e7175
  | 7, 0 => 0xa35e04f0a1ce84e0a15f3e709e8b8d7099de71f098f4acd09784a48090bc32608c7817008c0e62f08a01360089a90f10891d3ec0858b50d084fcf620846faa107fc343f07d0f22207c502a807bd204807a21f26079d593f07649684074f7bec074e8b36072b8fbc06eb86ba06c6ce2805d687110581c80d0581832304f7f9a004e02bd404cf7e7604c274a2048598db045ad5920453a716042cac6f03e62a9203b52bee037177e70370c2f70306204d03037fac02ff5ee202f3ef2a02d6b59702c3a51a02b5072002af43b6029c58720268c7ad0222e384021f21580209e45301d9bbc601c0909e014ad04800e7463600d8376400cb95c900b0dc93008cadbf
  | 7, 1 => 0x1443a9331385109f13608136134c178f1333ac3613208772127533381250a6cc12456c1d12365c3b1217d218120d0f3e11dd249b11c78b4a11b5688e119c0cd811925abc117344df1171bb40112ebfc41129b4bb1101aadf10ffcc9c10b42ce010820ec2106c29871066cc861023f01b0fb3c6fe0f83abb90f026a0b0ed1cef50e820af00e5da48e0e150fb00e07e7d70df55ab60dce8b570dc590c80d933ef30d783e9d0d65691d0d5877940d3044cc0d1cb5990cefce3c0ce5a85b0ccac0af0c965ca70bda75390ba74abb0b9faaee0b424db40b3ce6620b37ca880b2abbb60b27aa5a0b0f40540b02508c0af09fa90a8a9ccb0a8970410a6cb8d80a40b730
  | 7, 2 => 0x1da94dd21d63285b1d2513cb1cfbd5e31ce15fc41cc6e9941caf01861c1b4f211c0da5871c0c404f1bf5e1041bf30c731bd7173a1bc4decf1baa94c31ba25f9e1b77b3c31b56186d1ad7126d1aba81ea1ab7357b1a3fed331a20136d19d3a8dc19ba7823193bb125190cafac19011df918a2c55c189b5790188ddd571874ded0186bea861861f38c183a5e92180bc52117f3691517c0edac17ac0ee3179f56e0179d473a177ee560176dceee174d7911173823b117319cfa172d951b17291e9616f4d72516e7374416a2df84169dd27e169c19ab166030cc1652a297165248d9163d2d1715b4f30415a2072c158098231562840b15209faf1506e03e148ced4a
  | 7, 3 => 0x284616bb282aaa3b2772f399275d7f382757f5d6274327e327006b9226b77d2026343f442629414a25f663cf25ea526725b4919b25796218250f809b24e5ae9b245a37a02457c9732449b05c240f7bce2407db7323daaaca23468ca1233bb5892324eae0231151c223088c272304fb0d22c9928a22ba3ec222b6f438226f8be6223d3ef62239875a221aca972203a0be21fc1be721af3d442192358f2174f9112169b0572139ea662123624f20d44a15207819f82071e495205f05c3205b4efb203127332014f6c61f989a2d1f732c101f6981191edc11f81ed15e401eaa288b1e9f194b1e8a09ba1e65ae7a1e545d791e40051e1e2708db1e17f8ef1db78e31
  | 7, 4 => 0x334882123315346132d8423c32988ce5328181fc3253bb3931d1db6931b8a78d31b6299731a1089d319fb393317052813164e7e831400f673131f056311bb38730ea050630e7574830c187483096061d2fde5ea72fa77c282f7295872f014c3f2e60f2aa2e30869a2e2df73b2e2d424b2dcef4e22db35b662da842c72d8598e42d13142b2d0d35552cc663a72c8965cb2c31cb812c09cb8b2bfb0b422bba203b2b8d7b032b7a8e1e2b57f9062b49e0652b4332852b40d7532b021c002b001e7a2ae907422acc7b582abcd6762a6230c02a5c92ff2a23f4e029f043fa29ee3a5929ecfe6d29e3487529ca4f0429018c1128d8470b28cac30b28c747de28611a12
  | 7, 5 => 0x3cd85cd23cabcc2d3c766e513c2e3a943c24b81e3bcbb1963b8ab2743b70ac343b4132bd3b3278ee3ae77a163ab1f0823aa8be943a9d51493a6b9dcf3a6769953a636dbe39e493de39db5d6439c0a70439baf75f39ae620139886664395d73d2393dc047390ef41a390150a338cb147138c5309538ab1dfb38460891383dbfd538153caa37e8a2b437c176d23765f7a636ed0eab36bd19183670e3b3364a8554363a718b3636526735fecd0835e429ae35cbbfa835c8ed5935becfe03582d567358272d035775a9935541c58354007b0352f1c33352c5bc134ff7c9134f45d3e34e232f434b92a0c349c32e33441319e3413512933a2557d3395ed03338a7f27
  | 7, 6 => 0x48efb45548bed02048b5d9e7486b857248471d16483e998a47a1ee1f479ddf18477f1ed3472c79c246dd813246dbfe32464c77314634331745d6044a4590dffd44e8105f449aec0f4490283043f3925543f2dd65438943f443595ccb434eac9e430ab45442d0432442c0cfc5428bfec1427d6d004278d60d424ae69e4234e40241f4a30541ee1c4e41ded95a41d04df240e77b5b40a2844f409158dc4088dc5340438986402b5d1e401e8c13400ed1ea3fed39773fd7371e3f66c3a93f5d3ac63f5a3a443f48fca23f4384b93f1eecde3f0028873ef8de9c3ec2225c3e663c503e64c5223e43a00d3dbcd7213d6d90453d2edc593d06d4eb3cdabede3cd8d711
  | 7, 7 => 0x5325823f531d9966530a146a5302960f52f4068052d75bf052c769455283b53e527c85de526fa38452351872522f72ed52132faf51f3d5ae51a52de3514aed3b5149e0dc50e5c09e507963dd50163bdf50145d9c4ff0f7644fc893494fb79e304fa2223c4f9e9e3c4f7b6c3c4f475a144eec97a34ed009f34ec45ac74e2df1d44e04f6154dfad1664debd66e4dc50b7b4d974eeb4cea2d1e4cb89b3b4ca055284c9b77ea4c940c4e4c5cf5284c574a4d4c44d5cc4c37c6724c1561fa4c03835e4bfae40b4bcddd2b4bc468224ba9c4c84b915ac24b846afa4b0f9b704afb74aa4add0e754a43093d49dd75b749c7f088499dfbb94966a7df496638ed49492cfa
  | 7, 8 => 0x5e3190c55e0501665de5ef405dc8ebe65dc555465daa32935d9bce225d92546e5d7a3f7a5d637a325d448e255d31a2e15d1790475c6f7e7f5c6f06355bf9ce315bca6b375b6d81d35b2251ec5adb56825a9addfb5a950a075a7d058d5a7aa1765a6937ff5a5319465a17fa7659edd0ec59e7324659e3cce559d31240599b44fb5998ce0d594ea540594cc6fd58d3650d5882c5a257ba3e1f5776848c57258dd657060b9056e763b256769f8f5670b7aa56650c99563011c7560dd108560077d455e5f96d55d15a3455b2637e559e62a2558beff5557d3f2d5506e36754ff352254c5c3a15493695a5490727553b1d01e53945c035336fdd7532e25d853276c7c
  | 7, 9 => 0x6a49116d6a19a57e69e10c5869ddd47969b666e969b55df0697c30296938c5786921447668e3348068c8312968b6fd346869fb9b6861f12767f7f0c367f50e0767cdcc3e679cae22677f8e6c67672dde67506bad673f4c2866ab5bb866545b9665f2120965e9496f65a3f96a658cbf66653b971b64e4a61b648df3186489f5e1644d64b363fa3f9b63a10d95638fa49f638aa6956379f60a63355dcf6331f99162fa3f2962edcbef62d2300862d1bbfe62b8b0a9627e365562750143622276fa61f799d661d7e5846181971b61477af361207369603ef224602d75d85ffb23d25fe8db155fc647715fbd65735f57bf115f0410315ecfe00a5e7a70745e3de3f7
  | 7, 10 => 0x738dd1b473528da1733aa885733149587330a1ff7318b35073168f657316891972f150dd72f0c8e172e4198a72cc7d5d7281be2d725d1312720702d1716dfdb3711f1ab270c2cd2570b14818709b53627089cf90704a3d7370302ad9702138a76ffad4406fe2cc036fc74e8e6fbc41e66f9c2aad6f41c2ea6f0d31046e9d2a606e05440d6d9deb9a6d7583aa6cfe8d256cfc67776cf2899a6ce602256ccbae7c6c9e3d336c99e6ea6c8ffb9b6c8e4d4f6c8b00e06c87f84c6c63aecc6c27a52b6bc42bca6ba070b36b9d61c06b99a8e66b8d1dea6b828e3b6b7f01cc6b4ae2e26b47c2456b0aceaf6aceb13b6ac05b686a8f1f1e6a79a86d6a5d6d8d6a556853
  | 7, 11 => 0x80b9885780b1f0ea8022da197fb729ae7f4cf4837f01dd537ebd748f7eb5b3787e7e89477e6e4f727e0913087de201937dd0fff87d71db577d58310d7d4034927cef37ee7c6ec6db7c61ad377c49dd877c24a0287bf91c577bf4613e7be6b32d7bdc248f7bbd82d77b957c737b6994847b0d64677b018f4b7a9d79747a9ac9937a5ea1907a261ce67a05a1ee79fecb8879ed83d579d3a5e379b4707779314a9d7911f3f078b02f9c78a2fe2178975718781831677777657a7713c9a176d1e14e768856e2763b0d3e76048d3e75b75f8775ae762f75524612750150c874e94e5574846fdc7480cfe8745ed5d27443ad3374198ff673ee95fc73d0fb9473a931b1
  | 7, 12 => 0x8e4d7ea48de891008d4523778d44168d8d33527f8d0644538cd964bb8c977c688c36d43f8bf362358bb65ea58b7186288b4ec28a8ad8f9228aa5ebc28a98fbfa8a915bbd8a4a0af68a39c5f9897e9e5c894d1442893bd15c89005f2788dc4f8288cffa1988c341aa88c28cba88c0da1088a92f108866b1e7884a06e7881334fb87ef607b87c77d8587bc1b07875bae168754db4c86c2390086909a6e867f2035864a1761860a47fc85eb1c9f85756bae851fcf6e84a25f6384931988848f919484890f1c847892e484554d618395fa1283134f628308235582f8317e828ecf8281e6b1c681ab1ba08152aa3f814e4b048130016b812d36fe811d48d480b9fb45
  | 7, 13 => 0x99beb85e999572f6992f8a63991a769d98d53f1898b01f7f9815cd32980233ce97e5b0e497bb0c79979656a29764ab6297202e2096ec295d96cecf1f96c9855e96c8486896a41741967ac3399605f6a395f6876295e59d64958b308f958548aa94ff4c5894d624d294c42b2494a9ef8994a76d719433ea8c941cc5ee9411040593a79cad93456430932bd1499305cfac92f8cca792ee370c9248a43492360b7f92274851921ce1829200bdaa91e1f5f691cdb0f491c827d0918c14c6912ca47d9110daea90faa9729094177790610a1790541a4f904a5705903a07b590243caa9007f4cb9007d2808ff34ee78f3b23878f1653088efb916a8ec1da9f8e8f3176
  | 7, 14 => 0xa73d3a72a72b462fa6d67604a651fbc7a641fffca60bcf3aa5bfecb8a56599eea56544aca5297a3fa4d55030a4cecc16a4832505a476667ba44afd1ea443ff5ca3e230dda3d3bf86a39e86e1a30ded96a2d4b0bba2ccd645a29f3795a1ff49c0a1c664f7a1c4a359a1995f28a148fe50a0c97d86a0ab460ea054c9bfa00738809f7e5b969f65e3899f1b55269f086ddd9ebdb20b9e88e1079e65b1059e23c3359e18a1319dc3b92d9da098de9d6a48e29d1992669cbc98229c89ed749c8253ef9c0bb4309bcb33b99bada4e99bab27c59b7f4c799b7d68289b70da9a9b6c60a19b464ee49b4066ff9b11dea19ad9fd089a94ac4e9a552cae9a2a8d2f9a1ae87b
  | 7, 15 => 0xb1e2dbb3b1ce3c7ab1c80ab8b19b44e8b1152b8ab10de5aeb0bc721ab0a79bf3b0420868afddf874afb28e18af9e9e62af9c5338af750a15af5c0aa0af3fb279af19711daf125e0eaf056e46aeaf1e9dadc0bf04ad97e07ead78508fad0898b4ace5c93aacc4bd5cac9d4b7eac5bd2c7ac131e25abd6af28abc8ba11ab915a7fab7b0b0dab60585bab443c5aaacb30b6aa9bbfecaa886d96aa858678aa2d1517a9e134e3a9d234e8a9be5ca7a999d69aa959a536a93f929ca92d13a9a92a37cda8d9d6f5a871e4ffa86b07e9a85a55eaa82e5aaba82b1c4ca818ec37a7e5240ca7dcc229a7c14a68a7a34756a77495a1a773e0b1a7642426a7510a92a74de5aa
  | 7, 16 => 0xbed35d5dbe13ee54bdfb7090bde9e6a2bdb2fc29bd8f8998bd837349bcf0e149bcd53f5bbcb7c169bc53f60abc42ac35bc1796e1bbd88bbfbb3b416bbb08f23ebad43c93babe8c3abaa00935ba7e2584ba700658ba6119c2ba0870b9b9f1baf6b9df1d6db9ab14e4b95c7f5eb94cd0e8b92e8527b914728db9000e94b89a4bd5b7d46b43b79fac04b796c3c5b773576eb72c1aa2b6fca314b6a0808bb5e2d962b5e0af2bb5e07078b5b104b2b59fe3d2b54b8786b530286ab5191e3eb5092934b4f05d68b4b74a9ab468e161b4523142b4445ac6b3f850b0b37366d2b36633f8b2df2d80b29ae7e9b299d111b26f6bf1b25f9167b2590934b2433ca9b2115aa0
  | 7, 17 => 0xce1f6b34ce1955c1cdb84aa7cd3fe4c5cd37f8cbcc88d239cc5c9d4fcc3eda2dcbd296edcbac0d68cb7e32e3cb761153cade76e0ca83fb01c9eeb17ac9d3eb7ec9c4ed31c99acde0c97a315fc945605bc8404e61c7d6f5bac7adb006c70ba9e1c6c83384c5ff39a1c5fce653c5f5b693c58ef2b9c5464492c537b917c4e94653c4a78efcc47541b2c4567e38c441be48c3fedd7ac3b68ee5c391be6cc3641024c363542cc31497b5c2f55353c285137dc1ef4465c1e4520dc1df61dcc18604b2c16f202fc1609695c15850b5c0faad6ec0c41093c05b6139c057b4e0c041c7fec035f744c005ea49bf9eaa8ebf83f7c1bf793978bf70ee5cbf6b2baebf027e85
  | 7, 18 => 0xdc8dce9edc8abbcedc57c43cdbc2816ddbbbd8b2db691560db45c9d8db142462dadac116daa84752daa3fcd7da970d0fda89dfb6da30ca5dda244473da05f54ed9ec8cf9d9c529f5d985908ad969bdaed9575986d94f15a6d92f797bd90399e1d8f87f4dd8acaa62d8774c02d7dfd91ed7d57f01d76d371cd74b9fccd72631afd71d3c72d6f6f7a6d6cf9d79d60d5617d6076318d600ba5dd56132d8d5520d5fd5031ffbd3fc7468d39f22dad3057f7ad2de7b90d2d081b0d2bc2dadd27dc9bcd275bea4d21a60acd1dfbb6fd1d3190cd1b441cdd1672bbdd14d1923d14c61b5d13bd951d0e8f49cd07f9071d07db22ed0563805cffd9ebccf007eb0ce2d735a
  | 7, 19 => 0xece67a42ec953893ec90f9bdec26442cec10b77aebb72cc2eb8d1f50eb12ade9eaf873b0eae4b72beae3a053eab93b33ea2caaf5e9ece863e9e99897e9b050ece8af397be7e72bfae7ce510ce7cb55f7e776ca17e763405fe711d468e6d5db68e6bd9ed7e667160fe64a82fee5d3c32de575d4bfe4e71ac0e4d3fea7e485ba91e47acfcce4687303e4632b14e44e0aebe3eb047be3d0f1e1e358905ce3006fe2e2d23cd8e2a5312be2a2270fe267e2dce10476d7e0c2e06ae09d2e7fe0781ce0e00806dadf8a884bdf743b54df3923bedeea97d0de92ec96de8b6f8ade2fe626dde3940cdd3a5e15dd1f1f72dd18b4c9dd0bf033dd0aa8ffdcc17b85dc9f5b07
  | 7, 20 => 0xffa3d970ff26c921fd9c6aa0fd0886c5fc9c3ac3fc798db2fc70c121fc707e5ffc5978d2fc057249fb3a3182fa7ade33fa6d2ca9fa2e214ffa292f47fa0eb0fff9b8ef71f9b09f95f9968cfbf87f3635f874c9fbf81300cbf7b4edd8f7289ff9f686d2f8f662c999f61c3aa2f617cac1f5bdfdcdf5bb9aa4f5a84b9df5a78aebf5194505f4ad01c5f49dc54cf48dc47df4574d34f3f58140f3667e36f29d48aaf264f621f25056e8f23705f8f21d5f56f20f11fff1a46b17f168147ef1368d1ff124c0caf0ce56a5f0771b39f0187fb4ef75e9e4ef6b6f41eed712c4ee858cb8ee81aff2ee7f31d1ee208f78edf7eeb4edded83cedb1d2a7ed4fac8a
  | 8, 0 => 0x19cec221191da05119056fde18d249fc17d0b1b817beeb92175364fb168f19c115ecdf7b158a5a4a14e4c638146bfc3013e03d4013d5d67113b9b29913a62290139e092c1398ef5013172ba71297dbf8127e0843120d0f3e12034bf411f2fca410cf47f7100673930f6354fd0ebf39420ea2ab780e8b8cce0df8ccb50dac57240ca807f80c96cc030c7be21b0c5d09e50c51f0e90b0609310b02508c0aefa66c0adca4e30a7c280e0a7b81a90a79ceff0a6e173a0a1fa6d608f2a5d907a4118e07778738072f7f9a072b44210703f3cf06a7e25c04e2615e0430c5bf03a207df039fa6b5030b9f2e02dfb56302c61e3b01dbcf0801701e9d009aa86a00274461
  | 8, 1 => 0x346d47b63380ffa7335439d7326090e2321af59831e4c1ee30f8a76830be63352fed1c872fa0f73f2ee480802ecb0af82e5e87332d9c2f0a2d964cd22d9095e52d8fa4172d194d4a2cfa0dc62c54b4db2be60a062adb030f2ad765462a92cbe42a8c93c12a6571862a4b17672a23fcd82a134ad929a94a66299e18fb292cd5a028e43b1e28d33cda28cac30b27fb74ab278bc27427561ea926c7b764263c19f42629e4ba2603f20d24c6e2852472386924582c84233af72222643afd21fceae3216a7a5e211ed87820ed85b020d44a1520c162cc20413c611f598dcd1dc4a91f1d29cf891c92f1f71c4f95081bfa5e071bcad3701b2c93f61a8e34071a69146e
  | 8, 2 => 0x4beff0934b846afa4b7de2204b53c2cf4a09aeb249f943504982a83a48c49ed0488128734827f46a47af64b847aeab8247aa86504795521e4747e7a8462e36a1460f7327454ab35b451c491b44618ebc4424224d43b590c3438943f4431145a442b3a25d423aaae84210a9cf41f4466341bedf3841579f7d413f3aa64129e34b40bb7374401c24793fa2db913f6bf1183f3c68383f22939f3ee651823ea9d6383e70b6583e64c5223ceb48163bef7fd43b7246d03b6409d33ae77a163acd677c394fb8b4392c4c5d38b598033842a06a379bce513799a41a3758d8c136c21e2336703f893621d650360b263135becfe035a63ddb352c5bc1351f28e734ee810e
  | 8, 3 => 0x69214476691c354e68cac957689a8b93687693c66810f87c67c38335676cf9c566b03c9966a00faf6660b8af6633c4bb65a3f96a6589e6d0648b31c763c0dad36256236e61437d3a6035215e5fe8db155f9c88fb5f2c42f95ed814615ec4e5225e7a70745e46c38d5e39d9dc5e10b92b5d220a4f5d10b1c75ccd19515c2d37a15be9bf4c5b104e755abc8ed05a659f515998ce0d58afec9557d4acff570b024e5627727b55b5695755b0691a55802c59555817c955432b305497707f53af9a6d53945c03536d36bc52f4ce4052bb119b520cb61851b693ab50da059f4fd860234fb656414f3dc68f4f2eb7bd4f23b3f54ef8d9b44d8b8bdc4c976bcf4c341356
  | 8, 4 => 0x7cc55b347be7163e7be224367b71e4607b6994847b4f81ea7b0410d47a72d59579eed83c796de2c7781bbe887761408c77180559770394487665f6b4762e03057610422375e3473375ae762f75a3384474a1af3c7433b9e773f2d57473effae773d6544573c806ee739aba4d736600f47331495872e473be72de8bd97265fc27724be98d712eded371246430709007b3703826c06ffad4406f18262b6f08a1796efb5b9c6e9f6f316def1a866ddf9bf86ddf391b6dc9ac696d7021b16ccba2d86caaddd26ca5b7746c9dac1a6c9c95426c7230226c64739d6c0355d96be59fe46bd100ab6ba28d866b6945db6ad2bbe86aad1ab569df908669a020e9698745fb
  | 8, 5 => 0x9a89a54c9a24df759a1ae87b98a02c3398204296980b9786971b78fa971b0b0c96bfd52d94a40e8993ef512a936e5d7d926d21cf92251e769223913491f25778913ca0a89117501e90ccaa0190bb5efa90541a4f903a07b59016997d8d0644538cf5db518cbb457b8c711cae8bd5dd3d8b313f378aebb8cd8abc432d8a98fbfa8a80765f8a59084f896c6154890870db88f3d1a288d9bf0888c0da10887fc317878f7c00873abcfc873a781286f6d09986b0ee8f85a5fba68529b7e6846c584a84554d61843c7a358389f4fc8379858d8338b34d832de156831979238269d1828160916380bf2f297ee6df907e3282a17e29b6107e29734e7dbe67387d6c2348
  | 8, 6 => 0xbc234ea6bb892955baf6b536ba7e2584ba6412eab9a197a3b91eec95b917cd8fb8a6039ab7f3667ab777c4cfb7304f88b6ec6992b6e81122b6b87180b6ad522db5092934b428e0a8b36f1e86b3294770b2eae545b12b8a76b0ba412eb011af5cafe6373aaf056e46adeac070ade478c5adb40031ada8e087acf61d51ac857047aba938e9aba72f48aa913bfaaa83b7faa990779ba9167427a8d9d6f5a8b166afa7a52599a7a34756a69ea38aa693bdeea6132c8fa4dddfcfa4c18116a3d3bf86a35d48d6a2dc573ea22ad984a1798e48a1227608a0c06308a0580e3aa01ea3699fdffdca9f7083209d9b0b2d9d7dd3be9d5b548d9c702a6a9af4a6149ac5a49b
  | 8, 7 => 0xdd836026dcdb46dbdc400327dc3c4b8bdbed03a1db9cc1d4da970d0fda3bba91d92f797bd8bf007fd8a058a1d7575791d64c5e49d56ac50dd54d50f2d513ef94d4e71ac7d4289873d422d79ed35e22d2d303e22ad170931fd134612bd0a58c92cfe6e6c3cfa4cb5dcf7e006acd75390ecd3d5fe9cce12fcccbd296edcb56f0a8caa8a944ca247a61c9ebfcccc95ae30ec85c2247c8056c20c78ef939c749d4ecc5abd254c5a4c6f9c5046d64c4c3a943c4724e40c42f1e97c3b68ee5c39c7c4bc397ce49c25b793ec24a4dcbc21e08d8c1e4520dc1c7c6d9c16ff612c0b1d38bc068b8e9c01f313fbe91cc00be9151c1bdfb7090bd29a123bceb6dddbc61b383
  | 8, 8 => 0xfea82cddfe27bbcafe1aa226fd95197efd4ed672fc53be82fbb7c077fba678c4fb8c9ad2faea3f8cfa2e214ff9073b8ff7705476f617cac1f5fca222f5d284e5f5a78aebf589f083f4ea3e47f43ab31cf2d80fa1f2cdd8a2f1b3c92fef56e089eeeb9debee9ef714ee5db8d9ee573222ee40ed3bec06ed34ebd29a6deb6e52dfe86b9dcae7d9c208e7b46f4be7ab06f8e7a23e5ee60659a2e5b3348ae5439b84e4ee52bee48b24f7e3db6be9e3006fe2e267e2dce234d57ce227e5b4e05891e7dff6d8e6df7e4a35df632782df333469deea97d0ded08536
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fe227e5b4dec9a6b6dac79d07d54d50f2cd3d5fe9cbc2a3a1c439c78cc2f82f95b777c4cfac905a35aa83b7faa11191f49983301d904481bd8cbb457b7be7163e6992b6f763e0daa35c4f4d0e4d8b8bdc475dbbe84328eb013dd5d1c13d421e4436c21e2331caa44b30be63352efa42272eaf12402a92cbe4227957f719d93785158a5a4a12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000ff000000ff000000ff000000f0f0f0f0f0f00000f0f0f0f0f0f0000088888888888800008888888888880000ffffffff00000000ffffffff00000000ff880000ff880000ff880000ff880000ff00ff00ff00ff00ff00ff00ff00ff00f0f08080f0f08080f0f08080f0f08080ffffffffffffffff0000000000000000
  | 0, 1 => 0xff888888ff888888ff888888ff888888ffffffffffffffff8888888888888888ffffffffffff00000000000000000000f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f088888888888888888888888888888888cc888888cc888888cc888888cc888888
  | 0, 2 => 0xfff0fff0fff0fff0fff0fff0fff0fff0fffffffffffffffff000f000f000f000ffffffffffffffffff000000ff000000f0f00000f0f00000f0f00000f0f0000080808080808080808080808080808080ffff0000ffff0000ff000000ff000000ffffffffffffffff8080808080808080ffff0000fff00000ff000000ff000000
  | 0, 3 => 0xffffffffffff00008888888888880000aaaaaaaaaaaa8888888888888888888880808080f0f0f0f080808080f0f0f0f00000ffff0000ffff0000ffff0000fffffff0f0f0fff0f0f0ff000000ff000000fffffffffffffffff0f0f0f0f0f0f0f080808080808000008080808080800000ffff0000ffff0000ffff0000ffff0000
  | 0, 4 => 0xff888888ff000000ff888888ff000000f0f0f000f0f0f000f0f0f000f0f0f000ff808080ff808080ff808080ff808080ffff0000ffff0000000000000000000000ffffff00ffffff00ffffff00ffffffffffffffffff88888888888888888888ff00ff00ff00ff0000ff00ff00ff00ffcccccccccccccccc8888888888888888
  | 0, 5 => 0xfffffffff0f00000fffffffff0f00000ff0000ffff0000ffff0000ffff0000ff00000000ffffffff00000000ffffffffffffffff0000000000000000ffffffff77777777777777777777777777777777f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fffffffffffffffffff00ff00ff00ff00ff80ff80ff80ff808080808080808080
  | 0, 6 => 0xff00ff0000ff00ffff00ff0000ff00ff000fffff000fffff00ffffff00ffffff80808080f0f0808080808080f0f080800000000000000000ffffffffffffffffffffffffff00ff000000000000000000f0f08080f0f08080f0808080f080808088888888000000008888888800000000f0f0f0f0f0f0f0f0f0808080f0808080
  | 0, 7 => 0xffffffffffffffffffffffff00000000ffffffffff000000ff000000ff000000ffff0000ffff00000000ffff0000fffffffffffff0f0f0f0fffffffff0f0f0f0ffffffffffff0000ffffffff0000000000ff00ff00ff00ff00ff00ff00ff00ffffffffffffffff000000000000000000ff00ff00ff000000ff000000ff000000
  | 0, 8 => 0xf0f0f0f0f0f0f000f0f0f0f0f0f0f000000000000000ffffffffffffffffffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffff0f0f0f00f0f0f0ff0f0f0f00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fff00ff00ff00ff00ff000000ff000000fff88888fff88888ff888888ff888888fff00000fff00000ff000000ff000000
  | 0, 9 => 0x8888888888888888ffff000000000000ffff0000000000007f7f7f7f0f0f0f0f7f7f7f7f0f0f0f0fffffffff00000000ff88888800000000f00ff00ff00ff00ff00ff00ff00ff00fffff0000f0f00000ffff0000f0f00000ffff8888ffff00008888888800000000ffffffffffffffff8080808000000000
  | 0, 10 => 0xffffffffffffffff70707070707070700000000000000000777777777777777788888888808080808888888880808080ff00ffffff00ffffff00ffffff00ffffffffffffff00ff00ffffffffff00ff00ff00ff0000000000ff00ff0000000000f000f000f000f000f000f000f000f000ff00f000ff00f000ff00f000ff00f000
  | 0, 11 => 0xfff0fff0fff0fff0ff00ff00ff00ff00ff00ff00ff00ff00ff00aa00ff00aa00ffffffffffffaaaa0000000000000000ff88ff88ff00ff00888888880000000088888888aaaaaaaa88888888aaaaaaaaffffffffffff0000ffffffffffff00008c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8cffffffff000000000000000000000000
  | 0, 12 => 0x8f8f8f8f8f8f8f8f8888888888888888aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffffffff0000ffff0000ffff0000ffff0000f0f00000f0f00000fff00000fff00000fff00000fff00000aaaaaaaaaaaaaaaa8888888888888888cccccccccccccccccccccccccccccccca0a0a0a0f0f0a0a0a0a0a0a0f0f0a0a0
  | 0, 13 => 0x8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8fffffff00ffffff00ffffff00ffffff008a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8ac8c8c8c8c8c8c8c88888888888888888cccc8888cccc88888888888888888888ff008800ff008800ff008800ff008800ffff0000ffff0000ffff00ffffff00fff0f0f0f0f0f0f0f08080808080808080
  | 0, 14 => 0xa8a8a8a8a8a8a8a88888888888888888a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0ffcc0000ffcc0000ffcc0000ffcc0000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0000000000000ffff000000000000ffffffff0000ffff0000ffaa0000ffaa0000fff8fff8fff8fff8888888888888888800ff000000ff000000ff000000ff0000
  | 0, 15 => 0xffffffff888888888888888888888888ffffffff00000000ffff888800000000a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f077777777000000007777777700000000ccccccccffffffff88888888aaaaaaaaff00ffffff00ff00ff00ffffff00ff00c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0ff00fc00ff00fc00ff00fc00ff00fc00
  | 1, 0 => 0xffaaffaaffaaffaa8888888888888888ffffffff000000008888888800000000f0f0f0f0f0f0fffff0f0f0f0f0f0ffff8f888f888f888f888f888f888f888f88ff00cc00ff00cc00ff00cc00ff00cc00ffff8888ffff8888ff888888ff888888f0f0f0f000000000f0f0f0f000000000000000000f0f0f0f000000000f0f0f0f
  | 1, 1 => 0xffffccccffffcccc8888888888888888ffffffffffff0000ffff0000ffff00008888888888ff88ff8888888888ff88fff0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a088888888cccccccc88888888ccccccccff88ff88ff88ff88ff888888ff888888ffffffffffffaaaaaaaaaaaaaaaaaaaaffff8888ffff88888888888888888888
  | 1, 2 => 0xffffffffffffffffff888888ff888888cccccccc00000000cccccccc00000000888088808880888088808880888088808888aaaa8888aaaa8888888888888888ffffffffffffffff8888888800000000fffa0000fffa0000fffa0000fffa0000fffffffff0f0f0f00000000000000000ffccccccffccccccff888888ff888888
  | 1, 3 => 0xc0c0c0c0c0c0c0c08080808080808080ffc0c0c0ffc0c0c0ffc0c0c0ffc0c0c0ff88888800000000ff8888880000000088888888888888888080808080808080ff00ff00ff000000ff00ff00ff000000ff00ff00ff00ff000000000000000000f8f8f8f8f8f8f8f88888888888888888fffffffffff0fff00000000000000000
  | 1, 4 => 0xffffffffffffffffcccccccccccccccc88888888880000008888888888000000ffffff00ffffff00ff00ff00ff00ff00888f888f888f888f888f888f888f888fff00aa00ff00aa00ff00aa00ff00aa0088888888888888888888888800000000f0f0a0a0f0f0a0a0f0a0a0a0f0a0a0a0ffff0000ffff0000cccc0000cccc0000
  | 1, 5 => 0x70707070707070707070707070707070fffff0f0ffff0000fffff0f0ffff0000fff0f0f0fff0f0f0fff0f0f0fff0f0f0ffffffffff00ff00ff00ff00ff00ff00ffff000fffff000fffff000fffff000f88888f8f88888f8f88888f8f88888f8faa888888aa888888aa888888aa888888ffffffffffff0000cccccccccccc0000
  | 1, 6 => 0xcccccccccccc0000cccccccccccc0000f0f0f0f0f0f0f0f0f0c0c0c0f0c0c0c088888888880088008888888888008800f0f0f0f0f0f0f0f0f0f08080f0f08080ffffffffff00ff008888888888008800000000ff000000ff000000ff000000fff0f0fffff0f0fffff0f0fffff0f0ffff88888888ffffffff88888888ffffffff
  | 1, 7 => 0xffff0000ffff0000ffff00000000000088888888888888888f8f8f8f8f8f8f8f88888888000088888888888800008888ff88ff88ff88ff88888888888888888800000000ffff000000000000ffff0000fffff0f0fffff0f0fffff0f0fffff0f0ffaaaaaaffaaaaaaffaaaaaaffaaaaaac0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
  | 1, 8 => 0xffa0a0a0ffa0a0a0ffa0a0a0ffa0a0a0f0f0fffff0f0fffff0f0f0f0f0f0f0f0ff88ff88ff88ff880000000000000000ffffff00ffffff000000000000000000fff0fff0fff0fff0f0f0f0f0f0f0f0f0ff00ff00ff00ff00ff00ffffff00ffffffff0000ffff0000ff880000ff880000ff00ff00ff00ff00ff00f000ff00f000
  | 1, 9 => 0xff00ff77ff00ff77ff00ff77ff00ff778f8f88888f8f88888f8f88888f8f8888ffccccccffccccccffccccccffccccccfff0fff0fff0fff000000000000000008880888088808880808080808080808077777777770077007777777777007700ff00ff33ff00ff33ff00ff33ff00ff33000f000f000f000f000f000f000f000f
  | 1, 10 => 0xcccccccc88888888888888888888888800ff00ff00ff00ff00ff000000ff000088888888ffffffff8888888888888888aaaaaaaa888888888888888888888888aa88aa88aa88aa888888888888888888ff00ff00ff00aa00ff00ff00ff00aa00fffffffff0f0f0f0f0f0f0f0f0f0f0f0ffff00ffffff0000ffff00ffffff0000
  | 1, 11 => 0xf0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0000000000000000088ff88ff88ff88ff888888888888888877777777707070707777777770707070fffaaaaafffaaaaaffaaaaaaffaaaaaa3f3f3f3f0f0f0f0f3f3f3f3f0f0f0f0f55555555555555555555555555555555aaaa8888aaaa88888888888888888888
  | 1, 12 => 0xffffffffffffffffcc888888cc888888ffffffffffffffff88888888aaaaaaaacfcfcfcfcfcfcfcf8a8a8a8a8a8a8a8a77707770777077707770777077707770ffffffffffffff00ffffffffffffff00ff00ff00ff00ff00ff00ff00ff000000ffffffffffffffff8a8a8a8a8a8a8a8a00ff00ff00ff000000ff00ff00ff0000
  | 1, 13 => 0xff88ff88ff88ff88ff88ff88ff88ff88ff00ff00ff00ff00880088008800880000000000000000000000ffff0000ffff000fffff000fffff000fffff000fffff0000000000ff00ff0000000000ff00ff0000f0f00000f0f00000f0f00000f0f00000ffff0000ffff00ffffff00ffffff00ff00cc00ff00cc00ff00cc00ff00cc
  | 1, 14 => 0xffaaaaaaffaaaaaacc888888cc888888ff00ff00ff00ff00ff008800ff00880088888080888880808888808088888080ffff8888ffff8888ffff8888ffff88888888ffff8888ffff8888888888888888888888888f8f8f8f888888888f8f8f8f77777777777700007777777777770000f0fff0fff0fff0ff00ff00ff00ff00ff
  | 1, 15 => 0xffffffffffff00000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0affffffffffffffffc0c0c0c0c0c0c0c0ff00ff00ff00ff00ff00ff00f000f000ffff0000ff000000ff000000ff000000ff00f000ff000000ff00f000ff00000088888888ff88ff8888888888ff88ff8800ff33ff00ff33ff00ff33ff00ff33ff
  | 2, 0 => 0xfffffffffffffffff0f0f0f00000000077777777777777777070707070707070ffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000ffff0000ffff0000aaaa0000aaaa000000ff77ff00ff77ff00ff77ff00ff77ffaaaaaaaa00000000aaaaaaaa00000000aaaaaaaaaaaa0000aaaaaaaaaaaa0000
  | 2, 1 => 0xfffff8f8fffff8f88888888888888888007700770077007777777777777777770f0f00000f0f00000f0f00000f0f0000ffffffffffffffffff88ff88ff88ff88ffff0000ffff0000888800008888000000000000000000007f7f7f7f7f7f7f7f00000000000000008080808080808080f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3
  | 2, 2 => 0xf0f0f0f0f0f0f0f0f080f080f080f080fff80000fff80000fff80000fff80000ffffffff00000000ff88ff8800000000cccc8888cccc8888cc888888cc8888888f8f8f8f888888888f8f8f8f88888888ffffccccffff0000cccccccc00000000ffffffffffffffff000000000000ffffaaaaaaaaffffffff88888888cccccccc
  | 2, 3 => 0x88888888f8f8f8f888888888f8f8f8f8a0808080a0808080a0808080a0808080ff00ff0fff00ff0fff00ff0fff00ff0fc0c0c0c0c0c00000c0c0c0c0c0c00000ff00ffffff00ffffff00ff00ff00ff008f8f8f8f000000008f8f8f8f0000000000ff00ff00ff00ff00ffffff00fffffffffff0f0fffff0f08888808088888080
  | 2, 4 => 0xaaaaaaaaaaaaaaaaaa888888aa888888ffffffffff000000ffffffffff000000fffffffffff0fff0f0f0f0f0f0f0f0f0ff00ff00ff00ff00ff00cc00ff00cc00888888888888ffff888888888888fffffffffffff8f8f8f8888888888888888800ff0fff00ff0fff00ff0fff00ff0ffffffffffffffff0f00000000000000000
  | 2, 5 => 0xff00ff00ff008800ff00ff00ff008800000000000000000000ff00ff00ff00ff00ff008800ff008800ff008800ff008800ff00ff00ffffff00ff00ff00ffffffcccccccc000000008888888800000000ffff0000ffff0000fff00000fff000000077777700777777007777770077777788888888ffff888888888888ffff8888
  | 2, 6 => 0xff00f000ff00f000ff00f000ff00f0fff0fff0fff0fff08880888088808880777777777777777777777777000000000f0f08080f0f08080f0f08080f0f0808ffffff88ffffff888888888888888888fff0ff00fff0ff00fff0ff00fff0ff00ffffffffffff88880000000000000000ffffffffffffffff7777777700000000
  | 2, 7 => 0xfffffffff0f0f0f08888888880808080000000000f0f0f0f0f0f0f0f0f0f0f0fffff8888ffff88880000000000000000ffffffff0000ffffffffffff0000ffff000000000000000077777777ffffffffff00ff00ff00ffffff00ff00ff00ffff777770707777707077777070777770700f0f0f0f0f0f00000f0f0f0f0f0f0000
  | 2, 8 => 0xff00ff00ff00ff00ff00ffffffffff00000000ffaaaaaa00000000ffccffccffccffcc0000000000000000000000000000ffff0000ffff0000ffff0000ffff000000000000ffff00000000ffff0000fff00000ffff0000fff00000ff00ff00ff00ff00f000f000f000f00088808080888080808880808088808080
  | 2, 9 => 0x88aa88aa88aa88aa8888888888888888000f000f000f000f00ff00ff00ff00ff000f000f000f000f0f0f0f0f0f0f0f0fffffffffffffffffffffffff88888888f0808080f0808080f0808080f0808080f0f0f7f7f0f0f7f7f0f0f7f7f0f0f7f7ffff0000ffff0000ffff0000f0f00000ff00ff00ff00f000ff00ff00ff00f000
  | 2, 10 => 0x808088888080888880808888808088880000ff000000ff000000ff000000ff00fffffffffffffffff8f8f8f8f8f8f8f800007777000077777777777777777777888888888888888888888888ffffffffffffffff0000ffff0000ffff0000ffffffffffffff88ff888888888888888888ffff8080ffff80808080808080808080
  | 2, 11 => 0xfffffffffff0fff0ff00ff00ff00ff00ff00fff0ff00fff0ff00fff0ff00fff0ffffccccffffcccc00000000000000000000ffff0000ffff0000ff000000ff00ffffffffffffffffffff8888ffff888880808080000000008080808000000000000000000000000000000000ffffffffffff0000ffff0000ffff0000ff000000
  | 2, 12 => 0xaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0cccccccccccccccccccccccc00000000ffffffffffffffffaaaaaaaaaaaaaaaaffffffff00ff00ff00ff00ff00ff00ffff00f000ff00f000ff000000ff0000000000fff00000fff00000fff00000fff0ff00f800ff00f800ff00f800ff00f80000000f0f00000f0f00000f0f00000f0f
  | 2, 13 => 0xffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffcccc00000000000000005555555555555555ffffccccffffccccffffccccffffccccafafafafafafafafafafafafafafafaff8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8fafafafafafafafafafafafafafafafacfcfcfcfcccccccccfcfcfcfcccccccc
  | 2, 14 => 0x33333333333300003333333333330000ccccccccffffffffccccccccffffffffaaaaaaaaafafafafaaaaaaaaafafafafffffffff00000000cccccccc000000000000000000000000ccccccccccccccccfffffafafffffafafffffafafffffafaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaa0000000000000000ff00ff00ff00ff00
  | 2, 15 => 0x55505550555055505550555055505550ccccccccffffccccccccccccffffccccccccccccccccccccccccccccffffffff00000000000000005f5f5f5f5f5f5f5f50505050505050505050505050505050ffffc0c0ffffc0c0c0c0c0c0c0c0c0c033333333333333333333333333333333aaaaaaaaffaaffaaaaaaaaaaffaaffaa
  | 3, 0 => 0xffffffffaaaaaaaaffffffffaaaaaaaaffffff00ffffff00ffff0000ffff0000fffffffff000f000fffffffff000f000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0ff00ff00ff00ff00aa00aa00aa00aa0000005555000055550000555500005555f0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5ffffffffffffffffffaaffaaffaaffaa
  | 3, 1 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaafff0fff0fff0fff0aaa0aaa0aaa0aaa0c0c0c0c000000000c0c0c0c000000000ffaaffaaffaaffaaffaaffaaffaaffaaffccffccffccffccccccccccccccccccaaaaaaaaffffffffaaaaaaaaffffffff00ff00ff00ff00ff000000000000000000000000000000003333333333333333
  | 3, 2 => 0x5555555555555555444444444444444400000000ffffffff0000000000000000ffffffffffffffffa0a0a0a0a0a0a0a0ffffffffffffffffaaaaaaaa00000000ffffaaaaffffaaaaffffaaaaffffaaaaffffffff00000000ffccffcc00000000ffccffccffccffccffccffccffccffccccccc0c0ccccc0c0ccccc0c0ccccc0c0
  | 3, 3 => 0xffffaaaaffffaaaaffaaaaaaffaaaaaaffccccccff000000ffccccccff00000000000000f0f0f0f000000000f0f0f0f0aaffaaffaaffaaffaaaaaaaaaaaaaaaacccccccccc00cc00cccccccccc00cc000000000000000000aaaaaaaaaaaaaaaaffffffffffffffffffccffccffccffccfafafafafafafafaaaaaaaaaaaaaaaaa
  | 3, 4 => 0xccccccccc0c0c0c0ccccccccc0c0c0c0ffffffff88888888ffffffff88888888afafaaaaafafaaaaafafaaaaafafaaaaccccffffccccffffccccffffccccffffffccffccff00ff00cccccccc00000000fffffff0fffffff0fffffff0fffffff0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0000000000000000055555555ffffffff
  | 3, 5 => 0xffffffffcccccccccccccccccccccccc3333333333333333303030303030303055555555505050505555555550505050ffffffff00000000ffffaaaa00000000fffffffff0f0f0f0ccccccccc0c0c0c033333030333330303333303033333030ff00ff00f000f000ff00ff00f000f00055555555000000005555555500000000
  | 3, 6 => 0xfffffffffffffffffffff0f0fffff0f0ff00ff00ff00ff00cc00cc00cc00cc00fff0fff0ff00ff00fff0fff0ff00ff00fffff0f0fffff0f0ccccc0c0ccccc0c0fcfcfcfcfcfcfcfcccccccccccccccccffffff00ff00ff00ffffff00ff00ff00ffffffffffffffffffffffffccccccccccccccccccccccccc0c0c0c0c0c0c0c0
  | 3, 7 => 0xf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a000550055005500555555555555555555ffaaffaaffaaffaaaaaaaaaaaaaaaaaacc88cc88cc88cc88888888888888888800333333003333330033333300333333ffffccccffffccccccccccccccccccccaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a055555555550055005555555555005500
  | 3, 8 => 0xffffffffffffffffffffffffffff00003030303030303030303030303030303000000000ff00ff0000000000ff00ff000000000000000000a0a0a0a0a0a0a0a00f0f0f0f0f0f0f0f00000000000000000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c00005555000055555555555555555555ffffffffccccccccffffffffcccccccc
  | 3, 9 => 0xfffffffffffffffffcfcfcfcfcfcfcfcccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccccffffccccffffccccccccccccccccccccccccccffccffccccccccccffccfffffffffffffffffffff0fff0fff0fff00000000000000000ffff0000ffff0000cccccfcfcccccfcfcccccfcfcccccfcf0f0f0f0f000000000f0f0f0f00000000
  | 3, 10 => 0xffffffffffff0000aaaaaaaaaaaa000000f000f000f000f000f000f000f000f0afafafafafafafafaaaaaaaaaaaaaaaafffffffffcfcfcfcfffffffffcfcfcfccccccccc0000cccccccccccc0000ccccfffc0000fffc0000fffc0000fffc0000ffffffffff00ff00cccccccccc00cc00ffffffff00000000aaaaaaaa00000000
  | 3, 11 => 0xfffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0fffff0f00000000000000000aaa0a0a0aaa0a0a0aaa0a0a0aaa0a0a00f000f000f000f000f000f000f000f00ffffaaaaffffaaaacccc8888cccc8888fffffffff8f8f8f8fffffffff8f8f8f8ffffff88ffffff88ffffff88ffffff88
  | 3, 12 => 0xffffffffff88ff88ffffffffff88ff88fffffffff0f0f0f0ffffffff00000000fffffffffffff0f0fffffffffffff0f000ff00aa00ff00aa00ff00aa00ff00aaffffffffffffffff5555555500000000ff00ff55ff00ff55ff00ff55ff00ff55ccccccccccccccccddddddddddddddddfffafffafffafffafffafffafffafffa
  | 3, 13 => 0xaaaaffffaaaaffffaaaaffffaaaaffffccccccccfcfcfcfcccccccccfcfcfcfcafafafaf00000000afafafaf00000000fffff0f0fffff0f0ffff0000ffff00008888ffff8888ffff8888ffff8888ffffffffffffffffffff3030303030303030ffffffffffffffffffaaaaaaffaaaaaaffffffffffffffffffffff00ffffff00
  | 3, 14 => 0xaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbffffffccffffffccffffffccffffffccaaafaaafaaafaaafaaafaaafaaafaaaf00007777000077770000777700007777cfcccfcccfcccfcccfcccfcccfcccfccaaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a0fff8fff8fff8fff8fff8fff8fff8fff8f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0
  | 3, 15 => 0x770077007700770077007700770077ff00ff00ff00ff00ff00ff0000000000ccccddddccccddddccccddddccccddddffaaffaaffaaffaacc88cc88cc88cc88f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0ffcccccc00000000ffcccccc00000000fffff000fffff000fffff000fffff0000000000000000000ffffffff00000000
  | 4, 0 => 0xfffffffffff0fff0fffffffffff0fff0ffff0000ff000000ffff0000ff000000ccccccccffffffffccccccccccccccccffffff00ffff0000ffffff00ffff0000fffff8f8fffff8f8fffff8f8fffff8f8fff0fff0f0f0f0f0fff0fff0f0f0f0f0cccccccccccccccccfcfcfcfcfcfcfcf0000000000000000f0f0f0f0f0f0f0f0
  | 4, 1 => 0xffffffffffffffffffffffffff00ff0055555555555555555555555500000000aaaaaaaaaaaaffffaaaaaaaaaaaafffffffffffffffffffffafafafafafafafaaaaaaaaaaa000000aaaaaaaaaa000000ffffffffffffffffffff000000000000ffffffffffccffccffffffffffccffccf0c0c0c0f0c0c0c0f0c0c0c0f0c0c0c0
  | 4, 2 => 0x330033003300330033003300330033ffa0ffa0ffa0ffa0a0a0a0a0a0a0a0a0ffffffffffffaaaaffffffffffffaaaa00ff00ff0000000000ff00ff00000000ffffffffffff8888ffffffffffff8888aabbaabbaabbaabbaabbaabbaabbaabbffffffffffffffffff00ff0000000000fffffffffffffffffffffffff0f0f0f0
  | 4, 3 => 0xaaaaaaaaaaaaaaaaaaaaaaaa00000000aaaaaaaaaa00aa00aaaaaaaaaa00aa00fffcfffcfffcfffcfffcfffcfffcfffc33333333000000003333333300000000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc00003333000033330000333300003333fffffffffffffffff0f00000f0f00000ffffffffff00ff00ffffffff00000000
  | 4, 4 => 0xffffffffffffffffeeeeeeeeeeeeeeeefffffffffafafafafffffffffafafafafffffcfcfffffcfcfffffcfcfffffcfcffaa0000ffaa0000ffaa0000ffaa0000ffffffffffffffffffffaaaaffffaaaacfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x401c0a0780d5000040081d070005000040601b0680950000401c0606400500004060170580e50000401c0a0240d50101501c1404c0060000400812028115000040400a0240050000403c070280d50000401c0a0380d5000040080c0240050000b0080a0240050000401c060200050000401c060140050000400c02004005
  | 5, 0, 1 => 0xbc0401c1a024006000040b80a02400500007018090b4005000180080a0242c50000401c0a0ac0d500004060020242a500004060290282850102701c0a0002460000401c2604c0050102501c0a0002460000401c14044005000040180908c0050000401c0a0880d5000040600a0242150000401c0a0800d50000401c0a07c005
  | 5, 0, 2 => 0x180dc0a02400500004028090d80050000401c0602400500018008350b400500034010070501350000403c070180050000401c060380050000401c0a0200d50000401c0a0140d5000040480a0243350000401c060240d500004008120c80050000401c060c40050001801c1d0b400500004060070c00050000401c0604c005
  | 5, 0, 3 => 0x1800844024005000040280908c0d500004094020500050000401c0910c0d5000041080a0240d500004104400280050003f0603e028095000040080a0243d500034060020742d50f03b01c0a0240060000401c060800050000406007074005000180743a0b40050002f0100704c0050000401c0a024395000040e00a0240d5
  | 5, 0, 4 => 0x34010180081d500007028090b40d50bc3f01c0a0240060000401c0a0442450001813007028005000040604b024005000041280704c0050000401c060ac005000040601d0e80050000401c0a124005000040600a1203a5000040501308c00500040028090b40050000401c4702400500046010070280950000401c09114005
  | 5, 0, 5 => 0x34010070180950000401c0a0c40d5000020741c0b40050000401c0a04c0d50004e008060240d500007050130b4005000180084d0b40050000409407050005
  | 6, 0, 0 => 0x3c0101804c3a0018000101801c0a16c0060000001040028090014001684e028090e8006000040605910c3a0018000fc02028090705860000406002028570018000600a0243a0b40060000406002158430018000d00406002028556000041500a04c1c00180014c181480a0380060001805c510242d0018000100202805070006000041400a0241c0018000d004060070284f6
  | 6, 0, 1 => 0x4194020244309180001007028640240060000418c02028130018000101801c6210c00600002024430702d00180006002184600b4006000040480702809001800010180080a0880060000405c120280900180001054028310700060001817c0a0242d001800010181780a080006000040600202809175800010020280807000600004060020285c0018000101801c0a038006
  | 6, 0, 2 => 0x40600705013001800010630080a0c4006000040080a1bc1c00180001012028611983360000406007028110018000100202856070006000041b807028200018000d004060020286d6000040080a1b01c0018000101801c0a1ac006000181a80a0242d001800010690080a024006000040080a1a01c001800010180080a19c006000040600a1882300180001007018611980d6
  | 6, 0, 3 => 0x5a01c0a0242d0018000d0040600208043600004060020287b0018000107a02809070006000181e4660e82d001800010181e00a02400600004060070287700180001c14184760b4006000041d4021d06600180001007028091cc006000041c8020280900180001007028620700060000406002028710018000101801c0a024006000040600910c700018000100702826024006
  | 6, 0, 4 => 0x4060070288800180001007028611d80d60000406002028870018000fc180080a21800600034060020280e0b58000d0180080a16c2d6000040600221409001800010180088410c00600004060831d009001800010820081202800600004028091c01c001800060022040920000600004060070287f0018001f8180080a0380060003401018008611f58000101801c0a1f0006
  | 6, 0, 5 => 0x4238020244300183c01018008130009170003c06007204090018000101801c7919800600004060900080a001800010180080a23c006000042383802809001800010180080a0ac0d6000180086d10c2d001800010180080a234006000180088c0242d0018000d0040080a0801c6000180288b0e82d00180001018228420280060000401c0a18489035800010630a40a024006
  | 6, 0, 6 => 0x34010180085910d8000d0180080a0242d600004060010243a00180006037028611980060000406002028092618000101825c0702800600004028611983600180001007028961980d6000040080a2541c0018000100702808000246000040080a2501c0018000100701861198006000180080a24c2d001800010920080a02400600034010181080a0258000101820802028006
  | 6, 0, 7 => 0x40600a2703a0018000600a0803a0b4006000040083110c1c0018000101826c0a0ac0060005a138020180900180006002018090b4006000041500a0381c001800010070286119839600004060290282b2698000100201c06024006000340f0040600204d800060070282b0b40060000001007028090354000100204c43070006000040080a2641c0018000d05a13802028096
  | 6, 0, 8 => 0x4008122846100180001007028a0188006000040080a27c1c0018000109e01c14198006000021847d0702d0018001680401c0a04c006000181400a0242d001800010180ac430e80060000418c020280e001800010182740702800600004008120282b0018000d0040600a024236000040606a004090018000d00406007024436000040605402443001800010020284f070006
  | 6, 0, 9 => 0x180080a1a02d001800010180080a1880d60000401c0a2a0660018000100a0ac3a070006000041c802028200018000600229c7d0b40060bc040600206809001c000101801c0a2980060000429407028090018001680401c0a0c40060000406002028a40018000101828c0910c0060003401007028090718000d018008791982d6000041500a0241c00180001002028a2070006
  | 6, 0, 10 => 0x40080a2bc1c001800010ae01c0a024006000042b40705009001800010a30280907000600004060ac02443001800010ab0080a0240060000406002028aa001800010651080a024246000180080a1bc2d00180006002028560b400600004060070204300180001018028090e80d6000000100705013001400010180080a0a00060000418c02028090018001680401c0a2a4006
  | 6, 0, 11 => 0x4060171440e00183f0100702814024007000040080a2d41c0018000100702808070006000040609b0286200180001018008b403800600004060071bc43001800010180080a2cc00600034010180284f0e980001007028092c8006000650080a0242d09180006007028620b400600053010120280900180001018008b104c00600004060022c0430018000101801c74024006
  | 6, 0, 12 => 0x418c020680900180001018188430e8006000040480a0243a001800010ba01c14024006000041b8070282b0018000101801c0a164006000040080a2c01c001800010020480a188006000042e407050b8001800010180280e0e800600018028091c02d0018000d004060020040960000401c062dc66001800010180285b0e8006000042b00a0241c0018000101801cb6198006
  | 6, 0, 13 => 0x40600a0443a001800010181a80a0380060000401c0a18409035800010180286b0e80060000406002028be00180001002028bd0700060000406002028bc0018000d004060020289c60003406002028200b5800010020384307000600034010180080a2a58001680401c0a0240d60f00401c0a02400091c0001007028092ec0060101501c1418476001c00010180081a028936
  | 6, 0, 14 => 0x4060c2028090018000600204c430b4006000180080a2642d00180001002028611983d6000040600a1dc3a001800010c10080a0380060f03b01c0a18466001c000100a1883a070006000040605002831001800010183000a024006000040600a0243a001800010bf01c0a02400600034010180082b10d8000100702806024006000040601404c3a001800010181400a04c006
  | 6, 0, 15 => 0x4060020280e315804060020680a218007000040600a2203a00180001042028611980d6000041500a0801c0018000d0040080a0ac1c60000401c0a02400311800060020c4430b40060000406002218430018000100230c09070006000040600a1fc3a0018001680403c07028006000040080910c1c0018001680401c0a0380060003f0603e02861199800010180287c0e8006
  | 6, 1, 0 => 0x406051024c80018001680401c0a02400600002028310702d00180001002028860700060000415007028090018000f018204090e800600004060791983a001800010630080a080006000040600201809035800010c10080a02400600004060022300e001800010c7008141840060000419402028130918000100231809070006000040609001c0a0018000080a04c1c0b4006
  | 6, 1, 1 => 0x4060290280933180001018008c332c0060000406002028050358000d0040600f0080a6000040600a0c4700018000100a1846608c0d600034010180080a16d8000600a0ac3a0b4006000340101826c0a025800010071846610c0d60000406002028ca001800010183240a024006000040600a04c700018000d01801c0a0242d6000181500a0242d001800010650080a0c4246
  | 6, 1, 2 => 0x43400a0243a001800060021106119800600004060cf028090018000d00406002050136000040600233843001800010cd01c0a1980d600034010180080a0458000101822802028006000180080a2bc2d0018000d0040600910c3a6000040080a1541c001800060a3028090b40060003c0101800868001800010180080603800600034010020480a0258000101826c06024006
  | 6, 1, 3 => 0x406007028d40018001180401c0a184666000040080a1b41c0018000100a02423000246000040080a34c1c00180001007028a71980d600004060d2028090018000101801cd102400600000060020742d001400010181400a038006000040609b028050018000d004060020280960000401c0910c0009180001007184661140060001801c0a0202d0018000100701866024006
  | 6, 1, 4 => 0x4060500280900180001007018613640060000406002028090e580001002028d8070006000040080a35c1c001800010020804307000600040028611982d001800010180280935800600034010070281402580006002038430b4006000180085b10c2d0018000100711c611980060000418c070280900180006002028d50b400600034010180080a1f18000d004028090e81c6
  | 6, 1, 5 => 0x180080910c2d0018000d004060070283160000406002028dc00180001018008a71f4006000040605402831001800010181bc430e80060000436c400286100180006002198da0b4006000020280e0702d0018000d03c06002204096000020285b0702d0018000d0040600702813600004060740243a001800010181080910c006000040605402813001800010021847d070006
  | 6, 1, 6 => 0x41080a0241c001800010180280e1c000600004060e20280900180001018008e110c00600034060020282b0b58001680401c0a080006000040604b18466001800010180280938000600018008c30242d0018000bc040600204c0060003c06002028860018000101801c1a024de6000340106e01c0a025800010180080937cde60000406002028dd0018001684e0080910c006
  | 6, 1, 7 => 0x406007028e70018000bc0401c0a024006000180080a3982d00180001018008e510c0060003c0100204c1c001800010180080a390006000040085910c1c0018000108e0080a0240d600002028090702d001800010180244308c006000e301007028090018000d00406083028096000042e8140243a00180001018028590e80060000406002028560018000d00406007028a96
  | 6, 1, 8 => 0x4060ef028ee001800010180081a024cc6000040080a024ed09180001002028093b0006000040600206868001800010540282b0700060003f010180080a04580006052028093ac0060000401c0a024ea0018000100a024230700060000401c26184760018000100702443070006000040600a0247000180001002028093a4006000040600a024e800182f0fc0702861198007
  | 6, 1, 9 => 0x406050028200018000d018028090e82d6000040600a024f800180001018008c304c0060000406002028f7001800010183d80a0380060000406007028f50018000d004060021d0096000043d0030080a001800010180080a21000600007028611982d03580001002028f30700060000418c020282b001800010180080a3c80060000406002028f100180001018028093c0006
  | 6, 1, 10 => 0x401c143f4660018000d0042e802050096000180082010c2d00180001c0a0242d00024600004060071b44300183c0ec180080a024007000040600230c3100183c010180080a044007000340101803c07029800010183f00a024006000340101801c0a039800010183ec0a02400600004060fa028090018000d004060021bc436000180080a3e42d001800010181500a038006
  | 6, 1, 11 => 0x40080a2701c0018000080a0801c0b40060000401c0618501001800010183bc020040060004e00806184660358000d004060070280960000401c0a18500035800010181500a0240060f004060020680e001c000d0530605202809600004008010241c0018000101828c0a03800600004060f6028090018003fc040600202809600004060070289300180001018008093f8006
  | 6, 1, 12 => 0x40600202906001800010020280941504600004060020244303580013802028091cc006000040600a08070001800010020ac430700060000401c0a40c0900180001063028090e8006000040600a025020018000101718c51024006000181080a0242d001800010ba14014024006000040600a3503a00180006007028b00b400600004060070180900180001018344090e8006
  | 6, 1, 13 => 0x180280908c2d001800010f40080a42c0060005a010070282b001800010180a40910c9a6000040080a0241c03580006007024430b400600004060020290a0018000d0040600213c43600034010180080a4258000d0040600a04c3a600000010180081d0014000d00401c061846660000406002420090018000fc1801c0a0245860000406002029070398000101801c0a014006
  | 6, 1, 14 => 0x401c0a0c400091800010180940202800600034010020284f071800010020480910c00600046010180080a0258000101801c0a1bc006000040600f0084300180001018068090e8de600004060020384300180001007028130002460000406007028560018000101826c0910c006000040610c028ee0018000d0040600a0c43a60000406002028d50018000101801c0a1a0006
  | 6, 1, 15 => 0x40600230c09001800010181080a04c0060000406002028490018000d0041500a0241c6000040603802809001800010180080a438006000040600204d0d0018000100f0080a070006000040080a0381c001800010021000a024006000040080a16c1c0018000109b0280907000600004060020444300180001029028090709a600004194070280909180001c0a0241c0b4006
  | 6, 2, 0 => 0x4060021fc43001800010181080a0c4006000040081404c1c0018040600201c0a04400700004060290080a0458000100202811070006000180080a4402d0018000d00406007028206000040080c18466001800010181500a0800060000b0080a184660018000101809c0202800600004060021f04300180001007018611d800600004024430e81c001800010180080a43c006
  | 6, 2, 1 => 0x40080a1f01c001800061150080a03800600018008010242d0018000101801c0a254006000040081202914001800010180080a0580e6000040600222043001800010180091310c006000040080a0241c001800010070291219800600004028140242300180001018008c6024006000040600202809445800010181280204c00600034010630080a025800010180081a024916
  | 6, 2, 2 => 0x42380702809001800010070191c1980060000446c0a0241c001800010180091a10c006000040600a3d43a001800010020287f070006000040600a04c23001800010181400a0ac006000040600a02519001800010180080a4600060000001007018090014000101800917038006000040600704c430018000101801c0a2640060000406007028f7001800011160080a024006
  | 6, 2, 3 => 0x401c0a04c1c001800010180080a025206000180082b10c2d00182f0fc180080a024007000180080a47c2d0018000101801c0a47800600034010180280e0e9800010180080a044246000041b80702443001800010180283108c00600004060070284f00180001002028880700060000419402028090358000101801c3110c006000040611d028090018000104a01c0a024006
  | 6, 2, 4 => 0x4194020282b091800010184900a0240060000400807028090358000d00406017144096000020282b0702d001800010180080a48c006000040600a24c3a0018000101801c0a28800600004060020292200180001007028310700060000403c07028000918000101801c0a27c0060001801c611f42d00180001007028611980d60003c008810241c0018000101802809484006
  | 6, 2, 5 => 0x4060420280e00192601007028140240070000406007028af0018000d0040606a028096000040600249409001800010180282b1c00060003401002024430718000600a2c03a0b400600004060060243a001800010022c4093a80060000406002028ce0018001684e0080a0240d6000180080a0242d035800010180080a3e40060fc040600202868001c000d0040600a0243a6
  | 6, 2, 6 => 0x400815028090918000d00401c141847660003f0600a0243a1618000101801c0a2d40060001803c020282d0018001684e0080a038006000180080a0382d0018001684e26c0a024006000040600a0143a0018000609b028090b400600004060020292900180006002029280b4006000040601b0686119980006029028090b49a60000406007029270018000d0180080a13c2d6
  | 6, 2, 7 => 0x400807050130018000101803c0710c0060005a01007018090018000101801c0e10c00600004060420280900180001018028dd0e8006000040600a0252d00180001018028094b000600018024430e82d0018000d00406002028f560000406007028b0001800010020292b070006000020480a0242d0018000d05a010070280960000401c0a0390b0018000112a0080a024006
  | 6, 2, 8 => 0x401c0a0250b001800028090e81c0b40060000406002028094c5800010180080a4c0006000040600219c43001800010184bc0a024006000040600a0252e269800010021d009070006000040602501c0a001800010180286f0e8006000040600a1583a00180006002050130b4006000040600a0382300180001018028680e8006000180080a0442d001800010630080a254006
  | 6, 2, 9 => 0x4060540282b001800010180080a4cc00600007028140242d001804060020540a04c0070000406007024430018000113201c0a02400600004060020281303580001007028090010460000406050028f50018000d004060020289360005306052024430018000100f01c0a0700060000401c0a0381c0018001680401c0a014006000041940a0243a091800010021bc43070006
  | 6, 2, 10 => 0x406029028132698000d0040600a0803a60001801c0a04c2d00180014c52028090700060002f01007184760018000d0180080a2c02d6000340101800806025800010180080a4d8006010180081502831001c00010180080a4d40060000406002028310358000101809c0702800600004060020253400180006002028880b4006000340101801c0a0ad800010180080a394006
  | 6, 2, 11 => 0x4060020040e0018000101826c0a0c400600034010180080a015800010020480a04c00600034010181400a02580001018028950e80060000406002025380018001b807028090b400600004060290283126980001018028094dc0060001801c0a0c42d0018000101801c0a218006000040609b0281300180001018028611982160000401c0a0241c001800010180080a3cc006
  | 6, 2, 12 => 0x406017504090018000101801c0a500006000040603110c3a001800010180080a4fc0060003406002024430b580001018008094f8006000042380a0243a001800010180080a0393d60000400812028310018004f00401c0a024006000040186119823001800010180080a4ec006000040601310c3a00180001018028990e8006000040613a02809001800010180080a4e4006
  | 6, 2, 13 => 0x4060020280e51580001002028095100060013c0080a0254300180001007018a7198006000040600a2883a0018000100a0c43a070006000340080a0241c0b5800011420080a024006000040604202820001800010cd01c0619800600034010180080a1bd8000100a04c3a07000600034010180080a1598000d00406002028686000040600702855001800010180284f0e8006
  | 6, 2, 14 => 0x406007029290018000106e01c0a04c006000040600a2bc3a001800010630080910c0060003c010180081100180001018008c30ac006000040600252809001800011490080a024006000040614802809001800010180280951c00600004060020280e0358042fc0202814024007000040609b028090358000d0040600a024706000041500910c1c0018000614601c0a184006
  | 6, 2, 15 => 0xba008140242d0018000d0040600204c436000040a41202809269800010180081320000600004060020280903580001018028b50e8006000040609b0280e0018000d00406002028956000041b807028310018000101501c0a02424600004008d10241c00180001018008611982a60001803c070282d001800060070280e0b40060001801c0a16c2d001800060021bc430b4006
  | 6, 3, 0 => 0x40600a0254e001800010180080a4a000600004060020254d0018000f0040600704c0060101501c0a05009001c001684e01c0a0240060001801c0a0242d001800010022c4130700060000401c0a184d90358000d004060020c4436000040600e10c3a00183c010180080a24c0070014c0600202886001800010020480a038006000040600a2c03a0018000101801c0a52c006
  | 6, 3, 1 => 0x40600910c3a0018000100206809070de600034010181500a0258000d00406002028a260000400812028090018000d0040080a0c41c6000040601b028090018040601501c0a04c007000040280e0e81c00180001007028090000d6000040600202950001800010180294f0e8006000040600f0080a0018000101826c0a02400600004060022f0430018000d0040080a04c1c6
  | 6, 3, 2 => 0x4028090e81c0018000101805c160240060000405c510241c001800010181a80910c00600018028130e82d00180001c06184660b40060005a0104202809001800010020280954800600034010180282b0e980001002028bc0700060000403c07028140018040601501c0a0c4007000180080a184660b180001007028140380060000406002029510018000105f1000a024006
  | 6, 3, 3 => 0x4050611d8230018041280202809000247000040600255468001800010180080a07c006000041b8070280e0018000101846c0a024006000040b80a184660018000105f028090700060000406040028090018000600a0c43a0b4006000040600a2183a001800010180080a5500060003c060022040e0018000d00406002028af60000401c0a0ac00091800010180080a54c006
  | 6, 3, 4 => 0x34010180080e10d800060020281d0b40060000456c020290b001800010180295a0e800600004060ef1a80a00182f0100706861198007000180080a025591618000d00406002028b06000045600202809001800168040280908c006000040080a55c1c001800010180080a220006000041500a025560018001680401c0910c006000041a80a0241c0018000d00406002028b56
  | 6, 3, 5 => 0x401c1a05009001800010180089310c006000040615f028090018000115e0280907000600004060070289c00180001007050a71d8006000040080a3d41c0018001500a0241c0b400600004060970080a0018000ec0401c0a02400600004060020280e5758000104a01c611d8006000040600700409001800010020280957000600004060420282b00180001018028550e8006
  | 6, 3, 6 => 0x40603e02809001800010070282b0700060000406163028090018000d0040080a0241c60003406002028130b58000100202809588006000040080a24c1c001800060022c0430b4006000040600202822035800010180282b08c0060000406161028090018000101801c2b10c00600034010180080910d80018c02028090b400600034010020280e0718000100205009580006
  | 6, 3, 7 => 0x42b40205009001800010ba00814038006000040600a0256400180006002028bc0b4006000040600205011001800010180a40a02433600007028090b4bb0018000fc180080910c586000180081a0242d3798000080a2c01c0b400600004008060241c0018000101801c0a0240d60000406050024430018000d0180080a0c42d600034010180080a2198000600a0383a0b4006
  | 7, 0, 0 => 0x40080a184660700d700018028b81983a0b4007000040600a185670e8007000000600a0243a0b400600004060c70080a1840070000401c0a29ca01980070000406002028612200070001801c61198430b4007000040600a598660e8007000040a402028090700070000006002028620b4006000040080a29cd9070007000040600a29c090e800700034010180080a25965700000010180087402400600018028961983a0b4007
  | 7, 0, 1 => 0x45b8180080a02400700004060021856d10c007000040601a184660e8de7000045b0180080910c007000040609b1846610c007000040080a1856b070007000041500a1850107000700034010180096a028097000000101803c07028006000000101801c0a03800600004060075a40a02400700000010180086f10c00600004060025a06610c0070001802861198230b400700034010180080a2e165700004060291846610c9a7
  | 7, 0, 2 => 0x418c02028614040070000406002028a75ac00700007028611981c0b400700004060025d06610c007000040600202809000c57000340101800973198437000045c8180080a02400700000010ba0081402400600053010180080a188007000040080a1857107000700004008121846610c0070003401018009700280970016f010180080a02400700004060020244300024700004060ac0080a024007000040605402809070007
  | 7, 0, 3 => 0x4008665e44307000700034010180080a0500970000426c0a18466070007000180080a185780b400700004060025540a0380070000406002028665dc0070000014c181480a02400600018029761983a0b400700004060630080a0240070003f010180080a04c0070005301018028090e80070000406002028615d4007000040a40a184660709a70000419407028611982470001833407028660b4007000041b80702861024007
  | 7, 0, 4 => 0x42e407028610002470000406002028615fc0070003f010180080a0c4007000180080a5f8660b40070001801c0a29c660b4007000040080a0241c00024700004060020297d1980070000406002028615f00070000406007028615ec00700004060ef01c0a024007000000101801c0a02400600004060020297a198007000040080a1856d070007000040605002866024007000040084002861198007000045b00202809070007
  | 7, 0, 5 => 0x3c01018009841980070000406002028093ac007000041846610c3a0700070000406002028a75b400700004061800286160c0070000406002028620e8007000040600202809608007000040609b028a7198007000040080a5d0660700070003401018008610244370003401002029731981c70003401054028611981c700004060026046119800700004061800080a080007000042e8180080a0ac007000043d01800801024007
  | 7, 0, 6 => 0x4060a7198430e800700004060020286615800700004060070297619800700004060025540a0240070000406002028611991170003406002028611d82d700034010630080a184667000040600702809000de700004060021858a10c007000040600a0243a001897000180080a199880b40070000400812028a71980070018701018028090e800700004618180080a02400700185010180080a0240070001800866024430b4007
  | 7, 0, 7 => 0x40600702990198007000180080a1858f0b400700004060025957910c0070000406002028616380070005a010180080a0800070003401002028610241c700034010180080a63466700004060025942010c007000180080a1847d0b4007000340106e06002028097000040605002861364007000040080a1846607000700004028141846608c007000040618c01c0a02400700004060020298b0240070005a01007028665e4007
  | 7, 0, 8 => 0x446c0a184660700070019306002028090b400700004060020297459400700034010180080a29c09700004060170080a2540070001800861364430b400700034010180080a1440970003406002028961982d7000040080a1858a0700070000001018028130e80060000001007018611980060001864802028a7198007000e3010180080a0240070000419402028660242470000406191028090e800700002028660241c0b4007
  | 7, 0, 9 => 0x3c010180080910c007000000d0180080a0242d600004061990080a024007000040080a59420070007000040611d028611980070000406007028616600070000406002028a765c00700034010180080a5986670000406002028090019670003c010180086165400700004128070286119800700004028a71983a070007000040600702861650007000042380702861198007000043340702814198007000040618c0088c184007
  | 7, 0, 10 => 0x4060070299b198007000040608c184660e8007000040086140443070007000041500a18476070007000040080a0241c0010470bc3f06002028611980080000401c0a050a7198007000340101801c0a1859a70000406002028a7628007000040600a204090e80070002f010180080a024007000041b8071846610c007000040600a198091c00070000001018028310e8006000182e402028610b400700034010180080a185677
  | 7, 0, 11 => 0x4060b901c0a0200070000467c020480a184007000040600f01c0a18400700004060b901c6110c007000040600702861038007000040600202809000cc700004194020286136424700002028613641c0b4007000040619e0080a19800700018028610243a0b40070003c00881184660700070003c01018184760e800700004060831846610c007000180080a0242d674007000040600a1859c0e8007000040600202443070007
  | 7, 0, 12 => 0x40600a184d91c0007000340101805c51184667000180080a29cd90b40070003c06002204a7198007000042e818028090e80070016f010180080a0800070003406002029761982d70000406007029731980070000406002024430b40070000418c02028611d80070003414c0406002028097000040600229d0110c0070000406002028616800070003c0100202809070007000042e8180080a188007000180080a594090b4007
  | 7, 0, 13 => 0x5a0100702861404007000041b807028a71980070000001054028090700060000406002029a40240070000406007050611d80070005a13802028611980d70000420c0a18466070007000180080a184660b40d70000406002029a31980070003f010180080a03800700004688180080a0240070003401018028611983a7000040600a29d650e8007000180a402028090b40070000400807028611980d7000040080a185a1070007
  | 7, 0, 14 => 0x40080a0241c0b40070000406002185a510c007000040605e02861594007000040080a29d01070007000000101801c0a08000600034010021846610c1c700004060020280e10c0070000406006184660e80070000001018008d102400600004008b1184663a80070005a0101801c0a024007000180080a1856b0b4007000040619f0080a184007000043d0180080a038007000042e40702861070007000040600262c6610c007
  | 7, 0, 15 => 0x406007028616a0007000040080a62c6607000700004060071856b10c0070013c01002028090700070003401018008a7198437000180a40a184660b49a70000406007029a71980070003c010180080a15400700004060b901c0a29c007001a60101801c0a0240070003c060020297419800700000010630080a0240064980401c0a050611980080003461c04060020280970000406083028a719800700034010180080a0243a7
  | 7, 1, 0 => 0x44a80202861198007000340101864402028097000040608302861594007000040080a2dc660700070000400815028611982470000406002028666a80070000406002028094b8007000180080a0242d000247000040600f0080a0240070003f0600a184660e858700004060026a40a0240070005a1389b028611980070000400807028090002470003f010180080a0240070001826c0a184660b40070000406007028a7188007
  | 7, 1, 1 => 0x3401002028a71981c7001ac0600202861594007000181846610c3a0b40070000406002029ab198007000040600230c0a0240070003406002029731982d700004060021480910c007000340101801c0a198097000040600206984198007000000d00406002028136000020480a184660b400700004060540286602400700004060c701c0a184007000341680401c0a1846670000406002050fd198007000042e8180080a3d4007
  | 7, 1, 2 => 0x40080a6c066070007000045b802028a0198007000040600a184664b89a70000400874184660700070000406007029af1980070000406002028666b800700000010180081a024de600034010180080a204097000000d004060020283160000406002028614000d700000010180280e0e80060000406169028090e80070000406002028616b40070f00406002184760009180005a0100701861198007000040600202862620007
  | 7, 1, 3 => 0x340101801c0a184d97000041940a184660e8247000040605402861364007000040080a6cc660700070000a184660e81c0b400700004060020280e3b80070003406002028610242d7000340f0040600218476700004008520280907000700004060021080a02400700000010180080a2f0006000046c8180080a02400700004008611d843070007001b1060020297419800700004194180080910c00700034010180088c184667
  | 7, 1, 4 => 0x406007028fd19800700004060020680910c0070000702814184660b400700004060500286140400700034010ba0600202809700004060071846610c007000000101805c5102400600004061b50080a024007000040600229c7610c0070000406002029b4198007000044c807028611980070000401c0a1846600104700004060021d0a719800700053060521846610c00700004060020290302400700004060290080a04c007
  | 7, 1, 5 => 0x406007028616e4007000000101817c0a024006000040600202888024007000340101801c0a024007000041940202809070007000180080a594200b400700004060290080a0c40070000406002028616e0007000046dc180080a0240070000406002029b618800700018028a71983a0b4007000040600a1857b0e800700004060ef028090e8007000040080a1859a0700070000001018028090e8006000040609b02861400007
  | 7, 1, 6 => 0x4060021980e10c0070000406002028093b80070000406002029bd6f000700004060021d061594007000040600202809558007000040604e0080a0380070001800861404430b4007000531480a18466070007000040600201c0910c0070000406002029410240070003401018008061846670005a01007028611d800700000010020244307000600004060170080910c0070000406002028666ec0070000406007029ba198007
  | 7, 1, 7 => 0x3c06002028090b4007000040600a184664dc007000040600202861704007000040600a5d8660e8007001c0010180080a038007000040080a185bf070007000041500a18409070007000040600a0243a000de70005a010180080a0ac007000040081a028090700070000401c0a18466070007000042e802050a7198007000040600a0243a1c0007000040080a29c7607000700000010181a80a0240060000406002028616f8007
  | 7, 1, 8 => 0x418c02028610240070000406002028a76fc00700002028614041c0b40070000001007050611d8006000040600a640660e800700004008070280907000700004060020297e1980070000405c02028090700070000406007028a719800700034010181400a1846670000406002184664e00070006e01c0a184660b40070000406002184667080070000406002028130002470005306052028a7198007000042e8181400a024007
  | 7, 1, 9 => 0x40600a185940e8007000042380a184660e8007000180080a0242d7140070003f010180080a0800070013c010070286119800700004194180080a02424700004060020244300058700034010180080a185c470001820c0a184660b4007000001680401c0a024006000040080a1980e070007000180080a0241c0b4007000040600202831000247000041940202861404247000040613a02861198007000040600202809001c37
  | 7, 1, 10 => 0x40619e01c0a198007000041c802028615940070003401018028616683a7000000d004060020280e6000340101800969028097000040600202866620007000040600a185011c0007000040600230c66024007001c7010180080a024007000040080a199c6070007000180080a29d010b400700034060021846610c2d7000040600a185980e80070000464c180080a03800700004060022c4611d80070000406002184664f8007
  | 7, 1, 11 => 0x4061cb0080a02400700000010180080a24c006000040096a0280907000700004061ca0080a024007000340080a184660702d7000045080202861198007000040600202907024007000040600a1840e0e80070000406002028090009170000406002029c919800700000010180086d10c006000180080a62c660b4007000040080a0241c000587000040600a66c660e8007000040600202443720007000040080a02505070007
  | 7, 1, 12 => 0x406002029657180070000406050028611d80070003406002028a71982d700034010180080a1857b700034010183bc02028097000000d004060020280960000406002028612f0007000040080a18466510007000040600230c613640070000406002029121980070013c0080a1846650c007000040600702984198007000040600202809434007000040600a5cc660e80070000406002029cc198007000040600202965038007
  | 7, 1, 13 => 0x452402028611980070000006002028b00b40060000001018008060240060005a01018028090e8007000040600a1846651c007010bf0080a050611980080000406014184760e8007000040609b028611980d70000406002029030800070000406002029ba3640070003401018028611987070000406007029ce198007000041506119843070007000040080a73466070007000000101801c0a0ac00600004060290080a038007
  | 7, 1, 14 => 0x180080a6cc660b4007001a601018028090e80070000401c0a184a019800700018008611d8430b40070000418c021846610c0070003c010180080a04c00700004060cd0080a364007000040604a0080a02400700004060070286174000700034010180080a0ac00700004238180080a0240070001800874184660b4007000040080a05009070007000040600273c0a1880070000001018028200e8006000040a4020480a024007
  | 7, 1, 15 => 0x43d01801c0a024007000040600a29c620e800700004008d118466070007000040600a185a80e80070000406002029d11980070003c010180080a0c4007000040600f01c0a02400700004060070280e02400700004060030080a02400700004194181080a02400700004008610244307000700004060615ac430e800700053010180080a2d400700034010180080a5d86670003f0101801c0a024007000041b8180080910c007
  | 7, 2, 0 => 0xba00814184660b400700002028611d81c0b4007000040600229c0910c0070006506002028090b4007001d4010180080a024007000041500a29c66070007000040080a74c66070007000040a412028611989a700034010180080a640667000000fc180080a02458600004748020286119800700004060070280910c00700004060290080a02400700004054070286119824700000010181400a024006000040600202813070007
  | 7, 2, 1 => 0x1801c0a184660b4007000180080a29c760b40070000418c02028a719800700000010180080a1a00060000406002024430009a700034010180080a1859470000006002024430b4006000045b8180080a188007000041b80202809070007000040600a0243a7580070003401018028660243a7000340101801c0a1850170000419402028611d82470000406002185d510c007000040600202831070007000040605402861404007
  | 7, 2, 2 => 0x40600202816024007000040080a29c09070007000040080a14409070007000040600a18466538007000040600a6bc660e800700000010180080a1bc006000180080a185bf0b400700004060020286175c0070000401c0a1980900024700004060021846653400700000010180080a1580060101501c0a05061198008000040600a184761c0007000180081a028090b40070005a13807028611980070005a0100702861024007
  | 7, 2, 3 => 0x40601b028611980070003401018028613643a70001800976198430b40070001801c0a1858a0b400700000010650080a0242460001800807028090b40070000401c0a184660000d700004760180080a02400700053010180080910c00700034010180080a1840e7000040080a18567070007000000080a0241c0b40060001805c02028090b4007000040605002990198007000040080a5986607000700034010180080a66c667
  | 7, 2, 4 => 0x401c0a184d90002470000406002029da198007000180080a199c60b40070000001018028091c00060000406007028666ec007000040600a3f4660e80070000417c4002861198007000040600226c0a0240070000406061198430e8007001d9010180080a02400700004060a323061198007000040081a18466070de700034010181500a184667000180080a1980e0b4007000040081202861198007000040080a0241c0009a7
  | 7, 2, 5 => 0x4778180080a0240070000406002024430e800700002029761981c0b4007000040600202809001dd700034168040600202809700004060020280e42c007000530100202809070007000040604202866024007000040600a6e8660e800700004060070286177000700004060020244376c007000040600a185b90e80070005a0104202861198007000340101800814184767000040080a184665480070003401018028090e8007
  | 7, 2, 6 => 0x417c0a1846607000700004061e00080a024007000040604002861198007000180096a028090b4007000045b0750080a1980070000418c02029ce1980070003469804060020280970000406007028614000070005a0101800806024007000040600277c0a02400700004028611983a070007000040601705861198007000340101828c0a1846670000405c511846607000700187010180080910c007000000d00406002028206
  | 7, 2, 7 => 0x1870100202809070007000040604e01c0a02400700004061910080910c0070003f010180080a0ac0070000406002029e1594007000040080a0243a0700070104a0080a184660002480000406002029ba360007000040600a29c660e800700034010180080a29c62700034010180080a185a8700004194180080a04c0070003c010180080a0380070000406017144a719800700004060750080a0240070003401018008615ac437
  | 7, 2, 8 => 0x40600a1980908c00700004060020280e07000700004194180080a0c4007000045b01820c0a0240070005a010180080a0140070000406002029bd5e40070000456002028611980070005a0100a1846608c00700004061e20286119800700004060020280942c00700004060071980910c00700004060420286136400700000010180081310c00600000010180080a264006000041500a184665580070005a010071846610c007
  | 7, 2, 9 => 0x40600230c61404007000180080a050090b400700000010180083110c006000340101801c0a18476700004060020680a04c007000180080a1846656458700004061320080a024007000180080a5d9650b4007000000108e0080a02400600004060290080a080007001c00101801c0a0240070000406054028611d800700004060020280900104700004008070281402400700004060070286662000700004008a719843070007
  | 7, 2, 10 => 0x1e5010180080a024007000040600201c0a04c00700054028611981c0b40070005a010cd01c0a1980070000401c0a1980907000700000010020281307000600004060170080a04c0070003b01007028611980070003c010180080a02400700004060020680a0c4007000040600a184667900070000406002029ba40400700004644020280907000700004060020286178c007000040080a1846657000700004060020280e0b4007
  | 7, 2, 11 => 0x5a01007028a7198007000040600a184d908c007001e7010180080a02400700004060020280907000700000010020283107000600004008141846658000700004060170080a0c40070000401c1a0506119800700004060020680a27000700004060cd0080a4040070000464c1801c0a024007000045780a18466070007001e6010180080a0240070000406007184d910c00700000060021847d0b40060002f01018008611d8007
  | 7, 2, 12 => 0x3c01002184760700070000406002028667a800700034010180080a3f46670006e06002028090b4007000340101800861198437000040600229d6510c00700004060020280971400700004061e90080a184007000040600a610660e8007000630080a184660b4007000000d00406007028096000042e8180080910c007000047a0180080a02400700000010181500a024006000040080a20409070007000040600201c0a0c4007
  | 7, 2, 13 => 0x40600a185d00e8007000000101828c0a0240060003c01018008a71d8007000042e80202809070007000047b0180080a024007000180080a144090b40070000406007029650240070013c010180080a024007000040080a18466588007000040080a7ac0907000700004060cd01c0a36400700034010180080a185b970000401c0a184d9070007000040600220c0a024007000040600a738660e800700000010180282b0e8006
  | 7, 2, 14 => 0x180080a0242d0009a7000040602901c0a0240070003f01018028090e800700004060020298f024007000040603e0286119800700004060021480a03800700034010183340202866700004060020286169400700004060170a40a0240070000406002185ed10c0070000406007028a73640070003401002028611981c7000040080a29d6507000700000010180080a2bc006000045b018008740240070003c010180081a024007
  | 7, 2, 15 => 0x4060027c0a71980070000406002028bc024007000040080a7bc0907000700000010182b00a02400600007028611982d2ec0070000406007028615ac0070003f060021846610c587000180080a7b8660b4007000000101801c0a020006000040600a024430e8007000180081a184660b4de7000043d018028090e80070000400806184660700070000406007028611980d700004060501846610c007000040600a038090e8007
  | 7, 3, 0 => 0x4061f10080a0240070003f0080a1846607058700018028611983a0b40070001805c51184660b4007000041400a1846607000700000010180080e10c0060000464c020286140c007000043d0181a80a0240070005306002028090b4007000042b4020506119800700004060b90080a0240070000406002018a719800700004194180080a0380070003401018028614043a700000010180080a2c00060000406002028d9620007
  | 7, 3, 1 => 0x4194021846610c24700004060027cc6610c0070000401c0a19061198007000021846610c1c0b40070000404807028611980070000405c12028611980070000406050028a71980070001817c0a184660b40070000406002029ba1d8007000040600230c617c800700004060070280900024700004060020680a0380070000401c0a18501000247000000104002861198006000040600230c611d80070005a1380a184660e8007
  | 7, 3, 2 => 0x406002028090013d700034010180080a6106670000406002028660240d700004060cd0080a1d8007000040080a0241c50c007000040600201c0a0380070003c010180080a080007000041a40202861198007000041b8180080a04c00700000010020280e07000600004009690280907000700004194180080a02400700004060170080a038007000180080a0243a0b40070000406002028617d40070000406002028097d0007
  | 7, 3, 3 => 0x1864402028090b40070000406042028614040070000401c0a184661cc007000041c802028611980070000456c180080a03800700004060020680a02400700034010180080a738667000000d004060020282b60000406002028200700070000001018008c3024006000041b8180080a0c40070000406061198431c00070000401c0a0986119800700018008a7198430b400700004060ef0080910c00700000010180080910c006
  | 7, 3, 4 => 0x40600a185000e800700018008811846620000700002028a71981c0b4007000043bc0202809070007000000100202809070006000047d8180080a02400700004060170080a02400700034010180080a185d070000406029028660249a70000406002028130009a700004060cd0080a2a40070001801c0a198090b40070000406002028093b40070000006002028130b40060005a01c0a184660b4007000041e80a18466070007
  | 7, 3, 5 => 0x34010f4060020280970000418c290286119800700004060020280920000700034010180080a03809700004060025a80a0380070000406002028310009a7000040600221461198007000040600f0080a198007000340fc04060020280970005a0604e0080a0240070000406002028095b40070000006002028310b400600000010180080a2180060000406002028613640d7000040609b02866024007000040286119870070007
  | 7, 3, 6 => 0x4238021846610c0070003c0600720461198007000040600a1850108c007000040080a0241c000de70000423838028611980070000406002028090000d70000406066024430e800700004060071850110c00700053010180080a04c007000040604e028090e80070000456c180080a024007000040600a29c661c000700004060290080a0ac00700034010180080a024437000040081202866024007000040600202809001457
  | 7, 3, 7 => 0x180080a29d650b4007000040080a64066070007000040600202814038007000040609b028613640070003c0101801c0a024007000ba06002028090b400700004008b1028090700070000406002028966f400700053010180080a0c40070003401018028611d83a70000406029028613649a7000040600202809414007000040600a199880e800700034010181080a18466700004060021859410c0070001801c0a184d90b4007
  | 7, 3, 8 => 0x4060070280907000700004060cd01c0a4040070000401c0a184760002470000400812028613640070000406002028130e80070005a010070286140000700004060020280932000700004008070186119800700004028660243a0700070000401c0a18501070007000040600273d8419800700004060170081a0240070000001007028611980d6000341684e0080a1846670000406002028b86f40070003406002028611982d7
  | 7, 3, 9 => 0x34010180286119823700126010180080a024007000000d0040600a0243a60000406007028090b40070000406007028a7404007000340101801c611984370000406002028310e800700004060020282b00024700004060541846610c00700004061e901c0a1840070000464c18028090e800700004060025c00a0240070000406061364430e80070005a1380201861198007000040080a185940700070001800806184660b4007
  | 7, 3, 10 => 0x40600202901620007000041500a1846607000700000010180082010c00600000010070280900024600004028613643a0700070000406002029f76200070005a010180080910c00700004060021847643400700004194180080a080007000181400a184660b400700004060020280e158007000041b8180080a038007000040080a66c6607000700053010180a40a02400700004060020280e1a00070000406002028a7650007
  | 7, 3, 11 => 0x60020285b0b40060000406029028090e800700034010180080a185007000040600a29cd90e80070003f060020286174000700004060020680a080007001a6010180080910c0070bc0406002068611980080000406002028510380070000001018008611f4006000042940702861198007000340101833407028667000047e4180080a0240070000406042028611d800700034011f8060020280970003401007028611981c7
  | 7, 3, 12 => 0x41b8180080a0240070000406002029fc1980070003b010180080a0240070005a0100202809070007000040600a184660e80d700004060027eca7198007000040604a008611d80070000415002028090700070000406002185a810c007000340101801c0a29c6670000418c020286119800700000060020280e0b40060001800969028090b400700004061fa01c0a1980070000406054028a7198007000040081418476070007
  | 7, 3, 13 => 0x1a6010020280907000700004060020681402400700004060071d0611980070000406002050a71d8007000340101813802028097000042b80702861198007000042b4070506119800700004060b901c0a02400700004060ac1846610c007000040600201c0a080007000040600a1856b0e8007000042ac020286119800700000010020282007000600004060170080a080007000041944202861198247000040600202809158007
  | 7, 3, 14 => 0xfc0401c0a05061198008000183bc02028090b40070000006002028090b4006000042e8180080a0c4007000041b80702861364007000040080a185a807000700053010180080a038007000040600a1847608c00700034010180080a19988700004008615ac430700070000401c0a184662c8007000650080a184660b424700004060071847610c00700000010181080a024006000042e8180080a04c007000530101202861198007
  | 7, 3, 15 => 0x42e807050611980070000401c0a18476070007000340101872802028097000041941801c0a0240070000406002028a76a00070003c010180080a0ac0070000406002028097fc007000040600a0243a000247000040600229d6b10c0070001802861198700b4007000000f0040600204c00600004060027f80a024007000042b00a1846607000700004060026bc6610c0070000406002029fd198007000001684e0080a024006
  | 7, 4, 0 => 0x406002028614040d7000180080a0242d000de700000010180280908c00600034010180080a80009700004060020282b07000700004060020280e0e8007000000101801c0910c0060003401193060020280970003401018008613644370005a01007028611980d70f00401c0a184660002480000401c0a184662ec0070000406002029e119800700004060cd01c0a1d80070000418c0206861198007000040480a184660e8007
  | 7, 4, 1 => 0x4060026e86610c007000040600202983024007000180080a0242d2ec00700004062020080a024007000042fc070286119800700034010180080910c007000040600202a0119800700004060020280958000700004060070680a0240070000401c0a0186119800701018008150286140400800004060020280937c0070000406007028a71d8007000040080a6bc6607000700004060023f46610c00700053010180080a024007
  | 7, 4, 2 => 0x40080a3f4660700070000406029028614049a7000180080a814660b400700004008611984307000700004060020287662000700004060020280976c0070003f010180080a2880070001801c0a185010b400700004061910080a03800700004810180080a0240070000480c180080a02400700004060c202861198007000000100702809070006000040601701c0a0240070000406002028090015d70003401002028613641c7
  | 7, 4, 3 => 0x40081202861404007000040600202881038007000040600229c6610c0070005a010650080a024007000040605f0080a024007000040080a6e86607000700004062060080a02400700034010180a4020280970000406002028090018970003401002028090700070000401c0a18466000c47000040609b0286140400700034010180080a29cd9700004008c318466070007000180080a185940b400700004060cd0086610c007
  | 7, 4, 4 => 0x415007028611980070003c06081184660e8007000040620a0080a0240070000406007028090005870000433402028660700070000406002018611980d700209010180080a0240070000406061404430e800700004060021a80a02400700004060020286402400700004060020480a02400700034010180080a1856b7000040600702a0819800700004060020280956400700004008c61846607000700207010180080a024007
  | 7, 4, 5 => 0x10180080102400600004060ad0080a02400700004060028300a024007000042e8180080a0380070000406002028fd594007000040080a29c660700070003c01018028090e800700004060075a80a02400700004060023440a02400700004060070286182c0070003406007028611982d7000181500a184660b40070000406051184663200070005a0100702861198007000041b8180080a08000700018028613643a0b4007
  | 7, 4, 6 => 0x40600a0243a0b4007000040600702814024007000040600a29d010e800700034010181846610c3a7001260101801c0a02400700034010020480a184667000040609b018611980070005a06002028090b4007000040600a0243a0700070001800814184760b400700004028614043a0700070005a0100201c0a0240070000406002028091cc007000340101826c0a1846670000406002028618340070000400807050611d8007
  | 7, 4, 7 => 0x210010180080a02400700004060020680a0ac0070000406007344611980070020f010180080a0240070000401c6119843000247000040600202861838007000043400a184660e80070101800815028611d8008000042e8180080a02400700000010180082b10c0060000406002028611d80d700018008615ac430b4007000040080a0241c3a80070000406002029eb02400700004060cd0080a59400700004194180080a0ac007
  | 7, 4, 8 => 0x40600a1846635800700004060020380910c007000040600201c0a0ac007000340100702814184667000041b81801c0a02400700000010020282b07000600004060170080a0ac0070000406029028611d89a70003f010180080910c007000041b807028614040070001801c0a184760b40070000418c070286119800700004060020286184800700004060028440a024007000340100a184660e81c7000040286119823000247
  | 7, 4, 9 => 0x406007029661980070003f010020280907000700004060611d8430e800700213010180080a02400700034010180086140443700004060421846610c0070000400812028611d80070f00406002028090009180000406002028090003370000405c630080a02400700004060020540a02400700004060025a40a03800700000010180080a0240d6000040609b028611d8007000043d0180080910c0070003401018028a71983a7
  | 7, 4, 10 => 0x340106e01c0a18466700004060021846637cde7000180080a3f4660b40070005a138021846610c007000340f0040600202809700004060020280e2180070001800861198430b4007000040080a0244307000700004060021400a02400700000010180a40a0249a6000043d002028090700070000006007028090b4006000040080a03809070007000000d004060020284f60003406002028613642d7000340f01800881184667
  | 7, 4, 11 => 0x34010180080a0241c700004028611d83a0700070000419418028090e80070003401002028614041c7000041080a184660700070003406002028090b4007000043d0183bc02028007000040600a0243a850007000000101803c02028006000040600a1846638000700004060ef0080a03800700000010180080a03800600018008c3184660b4007000000101826c0a0240060005a010180080a04c007000040600706861198de7
  | 7, 4, 12 => 0x40600a29c760e800700034010180080a0242d700000010180080a0440060000406042028a719800700002028611981c0b400700004060611984308c0070101805407028614040080000001018024430e8006000530101801c0a02400700004060020286185800700004060a50080a024007000e3010070286119800700215010180080a0240070005a010180080a0c400700000010020480a024006000042e814184660e8007
  | 7, 4, 13 => 0x180080a0242d0019670000401c0a184663a800700000010180080a1f0006000040286119823070007000000100a0243a0700060000406017028090e80070000401c6119843070007000040600a184661c0007000042b8180080a024007000040080a184663a40070005a13802028a7198007000180080a29c660b4007000041500a184d90700070002f0100702861198007000040601a028090e800700000010180081404c006
  | 7, 4, 14 => 0x10180080a220006000040080a0241c558007000040600202443001c37000040600a29c6608c007000041b807028611d80070fc0406002028140240080000406002028091c0007000040600729c6610c0070000001007028140240060014c010180080a03800700000010180080a1fc006000040080a184663b4247000040080a184663b00070000406002028092c80070000418c0202861364007000181480a184663ac007
  | 7, 4, 15 => 0x3401018008520280970003401018008611d84370000401c0a29c6607000700218010180080a024007000000f01800881024006000040600a0243a00058700004060021847620000700004060020280985c007000000101801c0a04c0060005a010180080a0240d70f00406002028090002480000406002028092ec007000042e81800814024007000041b8180080a0ac00700004060022c40a024007000040604e0080910c007
  | 7, 5, 0 => 0x3c0101801c611d800700004060020282b0009a70f03b060020286119800800004008b11847607000700000060020282b0b400600004060bf0080a024007000041380202809070007000000106e01c0a02400600004060fb0286119800700034010180080a04c007000040600702881024007000040616a028090e80070014c010180080a024007000000101801c0a0c4006000340600a184660e82d700004060ad01c0a024007
  | 7, 5, 1 => 0x406054028611980070101805407028611d8008000042e81801c0a024007000040600202809000c470003414c181480a184667000040600a050090e8007000000d00406002024436000ff010180080a1846670005a010180080a03800700034010ba008141846670003401002028611d81c70005a0101826c0a02400700034010650600202809700004060020244343400700007028611982d00024700034010180080a0c4007
  | 7, 5, 2 => 0x42e8500506119800700004060540080a024007000000d0040080a0241c6000340101805c0202809700004060070186119800700004060d1184660e8007000040610c0080a038007000180080a024430b4007000f406002028090b4007000180080a038090b400700034010180081a02809700053010180080a0ac007000340101801c0a184667001a6010180080a0380070000406007028a75940070003f06002028090b4007
  | 7, 5, 3 => 0x40610c0080a0240070003f0600702861198587000040080a1846641504700004060021846610c0d700004060020282b0e8007000040601501c0a024007000041b818028090e8007000040600202a190240070004e0080a184661cc00700004060290080910c0070000418c0a184660e80070000405c6314461198007000181080a184660b40070005a010180080a024007000340101800807028097
  | 8, 0, 0 => 0x10180080a19a1c001c00000040600a199790e800700034010180080a184760020000000406002029af198007000045b01801c0a18466002000010ba0600202861594008000000101800a1b02809001c000000406007028611d80070005306002028611982d002000010182e40202861198008000000d0040600202866025c00010180080a18466868008000040080a185ef1981c00200000004060ac028611980070000001018008142e066001c000101802861198430e8008
  | 8, 0, 1 => 0x10180080a3f466001c0014c04060020286187800800034010180080a2586600200001018874020286119800800000010180086119843001c0001002028611981c50c00800000000040600702809001800010180a402028660240080003f010180080a18501002000010180080a184a01980080000400969028611981c002000010650600202861198008000000d0040600202861365c0006002028611983a0b4008000000101801c0a25866001c000101801c0a18466000248
  | 8, 0, 2 => 0x5a010180080a184090020000fc04060020286187c008000040618c008611984300200000004060cd0080a19800700004060290080a184d9002000000040080a18466070007000047d8180080a184660020000101805c0202861198008000040600202861198ed002000061910080a184660b400800000010180080a6e866001c00010180081a028611980080000406002028a71998800200000034010180080a02400700004060025a40a29c66002000000040600230c61198007
  | 8, 0, 3 => 0x4008b1028611981c002000010180080a18466414008001c001018028611983a0020000118c0080a184660700080000001018028614043a001c0001002028611981c000de80000406002028a76d866002000010181380a184660e800800034010180080a1846610e0000000406002028a719800700004060020286119880002000010180080a19809000248000340fc04060020286119a0001681813802028611980080000406002028611996d002000010180096902861594008
  | 8, 0, 4 => 0x3f010180080a1847600200049804060020286119800800000010180080a61066001c000003401018028611983a70000406007028611982d0020000101805c02028616840080000464c18028611983a0020000101801c0a18466070008000040600202861198c80020000101805c0206861198008000040618c0080a29c66002000010180080a184d900024800000010180080a185bd001c00011930618c0080a1840080003c0101801c0a184660020002e8180080a184660b4008
  | 8, 0, 5 => 0x406029028611983a002000010180080a6e861198008000000fc040600202809001c000d0040600202861024008000000101800a2019843001c000f004060020286602400800000010180080a185d0001c00011f90600202861198008000040600a185651983a0020000d0047e0180080a18466800000010070286119800091c000000406007028610240070005a01018008611984300200000000010180080a0ac00600053010180a40a18466002000010186300202861594008
  | 8, 0, 6 => 0x10181080a18466001c00010180081a0506119800800004061800080a185650020000d0040604e0080a18466800004060b901c0a1846600200001221060020286119800800000010180080a02443001c000106e06002028611980080000406002028660241c002000010180080a29d7419800800000010f40600202809001c000ec0406002028611980080005a01002028611981c00200000004060020280e0240070000415002028611981c002000060025a40a184660b4008
  | 8, 0, 7 => 0x406002028620018000d004061ca0080a184668000041941801c0a1846600200001018028611983a0002480000406002028613641c002000010188880202861198008000001684e0080a18466001c00000180080a184660b4007000040600273c0a29c660020000119306002230611980080003c010180080a184d90020000d1c0010180080a1846680000001018028611d83a001c00010180081a029b0198008000000d0040600202861405c001680406002028a7198008
  | 8, 0, 8 => 0x180080a184660b4bb002000010188080202861198008000340101800861198430020000116e06002028a7198008000040600202861199600020000101801c1a02861198008000040600202861198df00200014c040600202861198008000180080a184660b40037a000000040600a1846608c00700034010180080a8006119a0000000001018028090e800600004060290080a1850100200000004060071846610c0070003401193060020286119a000000180080a1858a0b4007
  | 8, 0, 9 => 0x207010180080a184660020000106506002028660240080005a010650080a184660020000101817c020286119800800004062060080a18466002000010180080a185010002480016f010180080a185650020000d004060290080a1846680003401002028611981c0020000000406007028a71980070003c010180080a185670020000d004060020286159466800000010183340702866001c000120406002028611980080000001007028611981c001c000101805c0702861198008
  | 8, 0, 10 => 0x4060028300a184660020000f0040600a184660e800800004060023440a18466002000010180081a02866024008000000d00406002028611d9c00001c0010180080a02400700000010180080a19988001c00010188280202861198008000040600702861198001620000fc04060020286102400800209010180080a1846600200000004060021980910c0070000406002028641846600200001018008120286119800800000010181380202809001c00010180080a18466564008
  | 8, 0, 11 => 0x4060020680a184d9002000000000d00406002028096000040600a184660e82d0020000101801c0a0506119800800000011930600202809001c0049804060070286119800800000010180086136443001c00168180080a184660b4008000040600a184660e81c0020000101800807028660240080000001002028660241c001c0016804008070286119800800004194180080a184d90020000101805c020286602400800004060020286119873002000010182b40202861198008
  | 8, 0, 12 => 0x10180a40202809001c000106e06007028611980080003f0101800861198430020000000406002028a73640070003c010180080a185010020000101800a110286119800800000010180080a59409001c00840040600202861198008000040600201c0a184d9002000000040080a184d90700070000001018028610243a001c000101805c02028613640080020f010180080a18466002000010ba0600202861198008000040080a18466070ea002000010180a402028611d8008
  | 8, 0, 13 => 0x101826c0a18466001c000d03c010180080a184668000040080a1846610c1c0020000000406029028611989a70000006007028611982d001c000fc040080a184660700080000406007028a71846600203c010180080a1846600091900000010180080a1856b001c000101718c02028611980080000406002028611d80009200016804060020286140000800004060020540a18466002000010180080a1850107000800000010180080a18466035c00010180080a185ef198008
  | 8, 0, 14 => 0x40601a028611983a0020000d00406002028611982d8000041b8180080a198090020000000406061198430e8007000530101801c0a1846600200000034010180080a5cc66700004060a50080a1846600200085404060020286119800800000010020480a18466001c000d00406002028611981c80000406002028a719843002000010650600a184660e80080003406002028611982d002000000040600202809000247000040600a184660ea140020000fc0406002028a7198008
  | 8, 0, 15 => 0x1018028a71983a001c3f010180080a05061198009000040600202861198700020000f00406002028611d800800000010070281418466001c00000040600202861628007000041b8180080a184d9002000010180080a198090009a8001870101801c0a18466002000010180080a184662c80080000006002028660242d001c0006002028611982d001968000000100a184660e81c001c000101805c0a184660e8008000042b8180080a1846600200001193060a302861198008
  | 8, 1, 0 => 0x10180086140443001c00010180080a1856540c0080005a010180080a1846603603c010180080a18466000249000040600202861198bb00200014c040600202866024008000040619101c0a18466002000010ba06002050611980080000406002028611d81c00200001018008b102861198008000040604e00861198430020000106506002028614040080000488c180080a18466002000000040600202965080007000040080a1846607156002000010180086119843001c38
  | 8, 1, 1 => 0x4060170080a18501002000010182fc02028611980080000413802028611981c002000000041b80702861198007000040600702881184660020000003c010180080a02400700004060020680a18501002000010182b407028611980080000406002028613640026a0000d004060021480a1846680000006002028613642d001c0070004060021846610c00800218010180080a184660020000003c0600220461198007000040600a184660e800162000010180080a1846685c008
  | 8, 1, 2 => 0x40600a050611983a0020000000406002028a7404007000000d004060021846610dc00010186000202861198008000040604e0080a29c6600200001193060021846610c00800053010180080a184d9002000168040609b028611980080003401065060020286119a000010180086119843434008001c001002028611981c00200000004060830286119800700000010180080a0241c001c00010180080a198090e8008000040600201c0a18501002000000040080a18501070007
  | 8, 1, 3 => 0x1c0010180080a185650020001680406002028611980080003401018008070286119a000010181500202861198008000000d0040080a18466071c000d004060170080a18466800004060021856519843002000010180080a184d90e80080000464c02028611981c0020000600202861198430b400800034010180081a0286119a0000fc180080a184660b4008001c0010180080a29c66002000890040600202861198008000042e81801c0a184660020000000406002028090b4007
  | 8, 1, 4 => 0x600a184660e82d001c00010180080a29d6519800800000010180085202809001c00010290080a184660700080000001018008611d843001c00010ba06002028660240080000464c180080a1856500200000004060021d06119800700004194180080a18476002000010020286159466070008000000d00406002028a7199c00010180540702861198008000041b818028611983a002000010180080a86461198008000040602900861198430020000119306002028a7198008
  | 8, 1, 5 => 0x4060630080a1846600200014c040600a184660e8008000040600201c0a18476002000000042e802050611980070000001002028611d81c001c000101805c02028611d800800000010650600202809001c000d004060025c00a1846680016f010180080a1846600200001018008611984300024800004060ac0080a18466002000010180a402028a71980080000406054028611981c002000010180081a028611d800800004060075a40a184660020000000406002029b3198007
  | 8, 1, 6 => 0x4618180080a18466002000000180080a185010b400700000010180080702809001c0061404060020286119800800000000040080a0241c00180000004060170080a024007000040600202861198eb00200000004060020680a024007000040080a184660700009200000004060070286119800700000010180080a29c76001c000d00406002028141846680000014c181480a18466001c000106e0600202861404008000042e8180080a184d900200000000010180080910c006
  | 8, 1, 7 => 0x10180096a02809001c000f004060021846610c008000000d0180080a184660b5c0064c180080a184660b400800000010180080a02400161c000d0040600202851184668000e3010180080a1846600200014c0406002028614040080000406191028611983a002000000040600202866718007000340106e060020286119a000010180080a62c611980080000406007028611980037a00001018028611983a0018980000406002028614040026a000000040600202866038007
  | 8, 1, 8 => 0x3c010180080a29c66002000011a20600202861198008000180a402028611982d0020000106e06002028611d8008000042e818028611983a00200000004060020281402400700004060021846610c2d0020000d053010180080a1846680003c01002028611981c0020000600202861594660b40080000406002028614043a00200006002028611982d67400800004060021846610c1c00200001002028611981c001048000040600a204611983a0020000bc040600202861198008
  | 8, 1, 9 => 0x406002028611992e00200006002028611982d000248000040080702861198000920000fc0406002028611980080000406002028a71982d0020004f0040080a18466070008000000106e0600202809001c00010180080a184760009a80000006002028611d82d001c000000418c020286119800700034010180080a184660ea000010180080a29c66070008000040080a184660702d0020000000406002344611980070005a0101801c0a18466002000000041500a18466070007
  | 8, 1, 10 => 0x14c040600202809001c00010180080a184760e80080000400852028611981c002000011b2060020286119800800004194180086119843002000000040600206861198de700034010180080a2046119a0000000406002028090009a70000406169028611983a0020000000006002028090b4006000040600230c0a18466002000010ba06002028614040080000406002148611984300200014c0406002028611d800800000010180080a14409001c000d004061910080a184668
  | 8, 1, 11 => 0x4194180080a29c660020000000406002028090e8007000040600201c611984300200000004008611984307000700004060170086119843002000000040605f02861198007000340101801c0a184660020001680406002028613640080000419402028611981c002000011b706002028611980080000001018028611983a001c00010180081a1846610c00800004060021480a29c660020000d0042e8180080a184668000000101805c5118466001c00010186d40202861198008
  | 8, 1, 12 => 0x180080a184660b5c500200001065060020286119824800004060021846610c0016200000000010180080a04c006000001680401c0a18466001c0006002028611981c0b400800000010186440202809001c000100201c0a1846607000800004060020680a29c66002000010170080a18466070008000042e8181400a184660020000f0180080a184660b40080000001018008a719843001c0001018028611983a000de8000040081a028611981c00200001018028611983a1c0008
  | 8, 1, 13 => 0x4061cb0080a18466002000010187280202861198008000000101801c0a184d9001c00010180080a41c61198008000000f0040600218476001c0001002028611981c00058800004060021846610dc80020000100202861199050700080003401018009690286119a0000000406002028810240070000000004060020283100180071c040600202861198008000042e8180080a184760020000101800807028a71980080000001002028a71981c001c000101805c02028a7198008
  | 8, 1, 14 => 0x10181400a18466001c0001065060420286119800800004060020281429c660020000fc040600702861198008000041b818008611984300200001018128020286119800800004238180080a18466002000010020281418466070008000040a4020480a184660020000000406002018611980070005a01018028611983a0020000d0040600202861364008000000d0040600202861199c000000406002028a759400700000010ba0600202809001c00010180080a18466434008
  | 8, 1, 15 => 0x40600202816184660020000100202851184660700080005a010180080a185010020000106e06002028a7198008000040600202a2529c66002000060020680a184660b40080000000004060020280e0018000101800861198430009a800000060021846610c2d001c000106e0080a18466070008000040600a184660e9d6002000194180080a184660b4008000000fc180080a18466161c000101801c0a1846610c00800004060290080a18466002000010ba0600202990198008
  | 8, 2, 0 => 0x4060021846610c3a0020000d05a010180080a1846680005301002028611981c00200001018008611984376c0080003401018028611983a002000000040600a184661c00070000006002028a71982d001c0000004060ef0080a02400700000000040600202809001800010180080a144a7198008000040080a184660700026a0000000419402028611982470001800807028611982d00200014c04060021846610c008000000080a184660702d001c00060170080a184660b4008
  | 8, 2, 1 => 0x3c010180080a184660020000600202814184660b40080000406002028a71983a002000010184c8020286119800800000010180080a18594001c0000004238020286119800700004008070281418466002000010180080a29d84198008000040604e01c0a1846600200001002028611983a07000800053010180080a29c66002000000040600202809000de70003f010180080a184d9002000168040600201861198008000040600277c0a18466002000011de0600202861198008
  | 8, 2, 2 => 0x42e802028611981c002000011ec0600202861198008000180080a144611982d0020004f004060020286119800800000168040600202809001c00010180080a204a71980080006e06002028611982d002000000340101801c0a184667000042e8180086119843002000011e8060020286119800800000010181500a18466001c000100202881184660700080000406002028611981c002000798040600202861198008001e5010180080a184660020001680406002028611d8008
  | 8, 2, 3 => 0x180080a184660b40026a000010180a407028611980080003f01018028611983a0020000101805c290286119800800000698040600202809001c000f0040600206861198008
  | 9, 0, 0 => 0x14c040600202861198008010180080a184660009a8000180080a184660b4007010180080a29c61198008010180080a144611980080106e0600202861198008010180080a05061198008010180080a184660005880000406002028a7198007010180080702861198008000040080a184660700070101805c0202861198008010180081a0286119800800004060021846610c007010650600202861198008010180085202861198008
  | 9, 0, 1 => 0x40600a184660e8007010180080a1846610c0080fc0406002028611980080000406002028613640070000406002028660240070d0040600202861198008000040600702861198007168040600202861198008010180080a18466000de8000040600202861198007010180096902861198008010ba0600202861198008010180080a2046119800801018644020286119800861c040600202861198008010180080a184660e8008
  | 9, 0, 2 => 0x10180080a184660b4008010180080a184660700080f004060020286119800800000010180080a024006010180080a184660002480000406002028611d8007010180a4020286119800800034010180080a184667011930600202861198008000040600202861404007010181380202861198008
  | 10, 0, 0 => 0x40600202861198007
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xfff00000000000001fe00ff007c0001ff038000000000038001c006380380000000000007ffffffffff8000000e00000000000e00000000fffe000001fffe0000000ffff801ffe00f80030003003fc000000000003ff8ffffffffff800000000000000000
  | 0, 1 => 0xe00c0c0c0800e00070018fffe063fffffffffe01c000e0031c01c0c7ffc000000000000000000000000000007f807ff80003fe0f8007fc0000fffffffffff8000000000007e001fe01fe1fe00ff007c0001ffff8030303020038001c0063803818f0060606040070003800c7e07031
  | 0, 2 => 0xffffff0ff007ffffe0ffffffffffffffffe0000ff0000000000fbfffffffffc00000000003ffc00000000000007f8000000000007fc0000c000c0000000000000000e063ffe000000000000000001ffe0003fffffffffc000000000000038188000000000000000000007ff8000
  | 0, 3 => 0xfff000000000e00070018e00e001c71818181001c000e0031c01c0c4003fc03fc000000000000003fff8007ffffff80003ffffff800003f000ff00ff000000000000fff0001fffffffffffe00ff007c0001fffc0000000000000000000000038007ff80000007fffc0000007ffffc0
  | 0, 4 => 0xe00070018fff0000001fe00001fe00ff00000001fff8003000300000000000003fff818fff8000000000000000000000000fffffffffffffffffffff000fffffff818181001c000e0031c01c0c4003fffc003fffe0000ffc003fe0fe078787860070003800c7007031
  | 0, 5 => 0xfffffffffff000ff800000001ffe000000007ffffe0007fffffffffc00000000003ffffff8000000000000000000007ffffff1ff3f3f3f7ff1fff8ffe71ff1f9c001fe01fe001ff00ff83fffe0003fffffffffc0001ffff003ffc01f0007fffe00000000000000007031
  | 0, 6 => 0xfff0000fff00007fffc00000ff83ffffffffffffffffffffe001fffc003000300000000000000003ff880000000007fffffffffffffffff000ffff000000000000000000000001800180000000000000001c0c40000000000038001c00600000000007f807f8000000000000007031
  | 0, 7 => 0xfffffffffffffffffffff0000000000000000000000000001ffe0003ffc00000000001ffffffc00001f8007f807f87ffffffffff8007ffffff0000000fffffffffff0000001ffe0001fffffff00007fe001ff07ffffffc000000000000000000000000000000000000000007ff8000
  | 0, 8 => 0xff00000ff007f803e0000fffc001ffffffffffffffffffffffffffffffffffc03fe01ff07fffc01ffff807f807ff803fc01f07ff8000fff00ff00f00ff807fc1ffff0000001fffe00000000000001ffe00038030303020038001c0063fff8188000000000000000000007ff8000
  | 0, 9 => 0xe00070018e00e0620000000001ffff00000000000003ffc03fc03ffffffffffffffc00000000000000070003800c0000000fffff0000f00ffff8001f000007c0000000001ffff0000000001ff03ffc0000000038001c00600000007fffffffff800000000000000000
  | 0, 10 => 0xffffffffffff007f803e00001f9c0000000001fe3fff1ffce3fe3f380030003000038001c00600038188007ffffff80003fffffffff803f000ffff000ffffffffffffff007c00000000000000ffff8000000000003fc000000001fe0000000001f0007f8000000003fc00007ff803e
  | 0, 11 => 0xffffff000007fffc00fff007c001fffe00000001ce6001ffe00d3fff3333328000000000000000000007fff8000070003800c0000000e38cccccca00e00070018e38e66bffe0000001ffffffffffffffff03f0303c303003e001f0073f038188000000000000000000000000000
  | 0, 12 => 0xfffc0ffc0f00e00070018e00e063c71999999439cc1ce61b5c71ccd7fffffffffffffe0000003ffffe07ff80000007f8000000000007fc00000000000ff000000000fffff81c71999999401c000e0031c01c0c7f03c3c3c3383e1c1f0c73f03e1c80066006600e0007000600007ff5
  | 0, 13 => 0xfffc0ffc0f00ff807fc1ffffe063ffffffe001ffffffff801ffffffb8e30333028039801cc06b8e3818f0078607840070003800c7007031fc0c0c0c0800e00070018e00e0620018180000000000e0001ffe00c3ffc0000003fffe0000fffffffe08007f807f8000000000000007031
  | 0, 14 => 0xe00ccc0cc800e00070018e00e062001980198038001c00180001ccd7f00000000383e00000003fffe0000078007807f8038001800007ff9000fffffff00000000000000007fffe000000039cc0000001fffcc03803fffffe0038001c0063803818fff80000007fffc0000000007fc0
  | 0, 15 => 0xe00c0c0c0800e00070018e00e0620000000001ffff00e00300000000003fc03fc070003800300003fff80000000007f8fffc7ff38000000ffffffffff00e00070018e38e66a001fffe0000000fffffffffe00f8003fc03fc38001c000c00003fff8007ff800000003ffe0007ff803e
  | 1, 0 => 0xe38ffffcca00e00070018e00e062000000000001c000e00300000000003ffffffffc01fe00f80003ffff00607fe040070003fe0c7fff031000f0f00000000707c000fff0071fff818181001c000e0031fffc0c40000000003fc01fe00f800000007ff807f807800000000007ff8000
  | 1, 1 => 0xffff0f0f0c00e00070018e00e063ffe0000001ffff0000001fffff03fff0303ffc038001c0063803ff880066006607f8007000600007ff5fc0f0f0f0c00e00070018fc0f873c01ffff81001c000e0031fffc0c7fff3333328739839cc36b8e399afffe0606040070003800c7007031
  | 1, 2 => 0xffffffffff00e00070018fffe0620000000001c1f0e0f863800000000030303000000001c0003803818f0066666650070003800c7007031ffffffffff00e000700180000001c700000001ffcc0000001fffff00003fc03fc0000000000000000007e078787860070003800c7fff031
  | 1, 3 => 0xf000f0000000000000000e062001e001e01c000e000601ffff0e40000000000038001c00600000007006060604000000000000007031000000000000007fffc00fff0000001fffe000000000000000000003803ff03fe0038001c00638038188007fffff8000000000000000000
  | 1, 4 => 0xffffffffffe0f8707c31cfc0f872000000000001c000e0031c000003ffffffc0000001ffff003ffc01f7ffe060607807fc03800ff007031000cccc00000000e73000fff0069c01818181001c000e0030000000000330033007000380030000399afff8000000707c00000007e07c00
  | 1, 5 => 0x3f003f0ff007f803e00001f9dffe0000001ffffff007c1fffff00003fc03fc3fc01fe00f83ffffff8007fff80000003fffe007ff803efff000000fffff800001ffffff81c0181ff81e01c000ff83fc01c0c78030303020038001c00638e3818fff8000000707c383e18e7e07c00
  | 1, 6 => 0xfc00000000e0f8707c31cfc0f800001fe01fe1c000e000600001f0e40030300000038001c00638000180007f807f87f8000000000007ff1000ffff00000e00070018e0000600000001ffe000000007fe0000004003ffffffffc01ffffffc003fffffffffffff8070003800c7ffffff
  | 1, 7 => 0xfff0000000ffff80000000000001c01818181001ff00ff83ffffc0c40030303020038001c0060000018f007fffe040070003800c7007031fff000000000000000000fffff81ffffe01fe1ffffff007c1fffffff8e33333328739839cc36bfff99a8007800780700038001800007c39
  | 1, 8 => 0xcc00cc01c000e000c0fffe66a001ffffffffe00ff007c0001ffff803ffff020000000000000000007ffffff800000000000000000000000ffffff0ff007f803e0000fffe001fffe0000000fffffffffe00ffffc000000003800000003fff8000007fff80000003fc00007ff803e
  | 1, 9 => 0xffff3f700007ffffe7fff007dfff818181001ff00e0031fffc0c7f03c3c3c3383e1c1f0c73fffe1c8007fffff8000000000000000000000c0c0c0000000000000000e0620007e7e001fe3fff1ffce3fe0038003fffc3cc0001ffff38fffc01f7ff8000007807fc00000f8000000
  | 1, 10 => 0xe00c0c0c0800e00070018e00e063ffe0001fffffff0000000001ff03fffffffffc038001c0063803818f0060606040070003800c7007031e00ccccc0800e00070018e00e06200199980000000ffff801ffe00d0003fc03fc3fc01fe00f80003ffffff80000007fffc0001fffffffc0
  | 1, 11 => 0xff807fc1ffff0000001fe01fe0000000000000000003fff0303ffc038001c00638038188001f801f87f8fffc7ff38000fcee38cccccca1ce60e730dafffe66bffe01fe01e3fff1fff9ffffe000071ccccccd78c67c633c9471c66571c60606040070003800c7007031
  | 1, 12 => 0xffffffffff00e00070018fc0e063fffffffffe01c000e0031c71ccd7fffc3ffc3c039801cc06b8e38188001f9f9f87f803fc7ff00ff8fcefffffff000fffffffffffffffffc001fffe0000000ffff801ffe0003fffffffffc039801cc06b8e3818fff80000007fffc0001ff8007fc0
  | 1, 13 => 0xe00ffffc0800e07fffc18fffe07e001fffe000000000e0001c0000c000000000000001ffffffc00001fffffffffff807ffffffff800003ffff0000fff00000000000000ff82001fe01fe00000ff007c000000fc003fffffffffffffffffc003ffffff80007867fffc00018e0007fc1
  | 1, 14 => 0xe38cccccca00e00070018fc0e062001fffe000000000e0001ffe00c3803000300003800000003803818fffe0606047fffc03800c7fffff1e00fffffff00e00070018e00e063fff81ff81e01c000e0031fffc0c47fc0000003fc7ffe3ff9c7fc7e07ffff807ffffffc0001ff8007fc1
  | 1, 15 => 0xffffffffffffffff81ffe019801401ff00e6035ffe0003ffffffffff8001c000c00003e1c8007fff80000003fffe00000003e000000000000000000000fff000000000000000000ff00001ffe0003803ffff020038001c0063fff81ffff8787fffffffc7c1fff8007fc7
  | 2, 0 => 0xffffffffffff007f803e000000003fe7e7e7effe00ff007c00003f3bfffffffffc0001ffffffc00001f8007ffffff800000000000000000fff00000001ce60000000e38e601ffe7e7ffffffffff1fffe001ff3c0000000000739839cc36800000071c00000000e73073986d71c7300
  | 2, 1 => 0xfffffc0ff800e00070018e00e0623fe00007effe3fff1ffce3fe3f3bffc000000003fe0000003ffc0007fffffffff80703fffe0c7fff03ffff000000000e00000000e00e0000000000001fffffffffffffe3f380000000000000000000000038188007f87ff9ff803fc1ff18007fff
  | 2, 2 => 0xff00ff000007f80000000e07fc000000001ffc00000001fffff0000000000000381ffff0600000007e060606040070003800c7e07031e00c0c0c0800ff807fc1fe00e063ffe0000001c1f0e0f86380000003fffffffffc0000000000000001fffffffffff8070003800c7e07c39
  | 2, 3 => 0xe00ffc0ff800e00070018e00fffe001800180000000000000001c0c4003fffc03c0001ffff07fffc01f0000000000700038001800007c00000fffffff00007fffc00fff007c000000000001ff00ff83e0000003ffc0003fffffffffffffc003ffffffff807f8007000000007007031
  | 2, 4 => 0xe38cccccca00e00070018e38e0620000000001fffffffffffffe0000003fffffc3fc01fe00f80003fff8007fff8000000383e0007ff8038e00fffffff00e00070018e00e07fc01ff81ff001c000e0031c01c0c7ffc03ffffffffe01ffffc003fe0fffff807f8000000000000000000
  | 2, 5 => 0xc0c000000007fffc00fff00600000000001ffff00007fe001ff07ffc0003023fffe0000060003fe0ffffffffffffffc0001ff8007fff000000000000e000700180000001ffe0000001fe000000001fffff007fcfcfcfdffc7ffe3ff9c0007e77ffe0606040070003800c7fffff1
  | 2, 6 => 0xfff0000ff0ffff80003e0000ff82001fffffe0000000e0001c01c0c47fcfcfcfdffc7ffe3ff9c0000007ff8060004007fc03800c7ff8000fffffffc0800e00070018e00e062001fffe001fe00ffff801ffffffbfff0303020000000000000000007fffffffffff8fffc7ff38000000
  | 2, 7 => 0xff00ff000e00070018000e063ffe01fe01e01ff00ff83fffe0003fff0303020000000000000000000007fffffffffffffffff800003f0000000000ff1fff8ffe7ffffffe001ffffffe0000ffff801ffe00fc7fcfc00fc3fc7ffe00f807fc7e77ff8000000007fc03fe0ffff8000
  | 2, 8 => 0xfff0000fffffff80003ff000ff82000000000039cc1ce61b40000003f03ffffc30000000000000000000007ffffff80003ffffff800003f000000000000007ffffff00000000000000001ffff0000001fffff00003fffc0000001fe0000000001f0006000600000000000007007031
  | 2, 9 => 0xe38c0c0cca00e00070018e00e063ffe000001fffff00007fe001ff07ffc000003c03fe01ff07fffc0007fffffffffffffffffffff007031000c000c0000000000000000e062001fe7ffeffe00ff1ffce001ffffffc0000003fffe0000000003fe00007f8000000003fffe007ff803e
  | 2, 10 => 0xc0c0c0800000070018000e062001fffe0000000ffff80000000fbffffffffffff81ffc0fe3803fff8001f9f9fbff8fffc7ff38ff8fcee00c0c0c0800e00070018ffffffe001ffffffe0000ffffffe00000ff803ffff020038001c0063803818fffe000600000000000000007031
  | 2, 11 => 0xffffff000007fffc00fff007c001fffffe00000fffffc1ffe00fffffc3c3c30000000000000000000007ffffff80003fffe00000003effffffffffffff8070018fffffe20000000000000000000000000000000000000000000000003fffffffff80000007fffc0000007ff8000
  | 2, 12 => 0xcc00cc01ce60e730da000e66bf81e1e1e19c1f0e0f86380000003fffffffffc739839cc36b8e399afff80007ffffffc0001ff8007fc1000ff0000000000000000fff0000001fffffe00000fffffc000000fc003ff000000001ffc0003ffc01f000007f8078000003fe0f8000000
  | 2, 13 => 0xfffffffffffffffffffffe38e66bffffffffffffffe0f8639fffffe400000000038c67c633c9471c6657fff8787867ffff83e18e7fffff9fffccffccf1cff8e7fcdffffe66bc01ff81ff1ffc0ffe07f1c01ffff8e3ff33febff99ffccfeb8e3ffffe07878786707ff83ff8ffe07c39
  | 2, 14 => 0x3f00000001f078f83ce303f0781ffffffffffc1f0e0f8639ffffffffff33ff33c739839cc36bfff99a8000000000707c383e18e00000000000000000e0f8707c31cfc0f873fffff99ff5ffffffe67f5ffffffc0033333328700039cc36800399a800000000000003fffe007ff803e
  | 2, 15 => 0x3333330e300718cf201c71995fffe1e1e19c1f0e0f8639fffffe7f03c3c3c3383e1c1f0c73ffffff800000000071fff8fff9ffff8cca0003300330e30071803200001995fffe001e01c000e000600001f0e40fc3c3c3cc7c1e3e0f38c0fc1e371c7fffe650e73073986d7fff33f
  | 3, 0 => 0xe38ccccccafffffffffffe38e66bffffffe001ffff0000001fffff00003fc00003ffffffffffc00001f0007f807f8700038001800007c39000ffff00000000e73000e380068000666666a0000e319e4a0000028003fccffd7fc01fe33f94003fffffffffffff8e733fffe6d7fff33f
  | 3, 1 => 0xfffcccccca1ce60e730dae38e66a001fffffe038001ce6181c71ccd400000000038001c000c0000000071c7fffe650e733fffe6d7fff33ffc0fffff0ce0f8707c31cfc0f873fffffffffe39cc1ce61b5fffffffffc0003ffc0000000000000000000000000000f83c7c1e7181f83c6
  | 3, 2 => 0x1c73333335e018700c3041c01811fffffffffe000000000000000003fffffffffc7000380030000399affffffffff8e73073986d0000000fffccccccaffff8e730dafffffea0000000001c1f0ffffe380000003f03ffffc3383e1ffffc73fffe1ffe07800780707c38001807e07c39
  | 3, 3 => 0xfffcccccca1ce60e730dafffe66a0000000001c1f0e0f8639ffe0000003fc03fc000000000000003ffffffe6667ff8e73073986d71c7335000f0f0000e0f8707c31cfc00070000000000039cc1ce61b5c71ccd7ffffffffff83e1ffffc73fffe1ff1c7fe67fd0e73073986d71c7335
  | 3, 4 => 0xf000f00e0f8707c31c000f873c018181811fffffffffffc01c0c7fff333332873fe39cc36bfff99afe07fffffff07c3fffffffe07c3f000ffff000e0f8707c31c0000001ffffffffe1fffffffffc1ffffffc0033333300700039cc3038e399a8000000000718cf8c6792fffffff
  | 3, 5 => 0xfc0f0f0f0ce0f8707c31cfc0f87207e1e1e1e63e001f001c00000f18000cc00cc38c67c633c9400066500000000007fffc73986d0000000000ff00ff0e0f8707c31c000f87207e1e001e03e0f1f001c007e0f18003fc000000001ffff00000001f0000000000718cf8c67928000000
  | 3, 6 => 0xffffffffffffffff803e0ffffffe001fffe0000000e0f8001f8000e0003fffc003fc01fffff83ffc01f7ffff807f8707c38001807e07c39fc0fff0ffce0f8707c31cfc0f872001fffe001ffffffff801ffe00fbffffffffffffffffffffff03e1cfe07878786700038001800007c39
  | 3, 7 => 0xff00ff01c000e000c0000e66a38e000066bc633e319e4a38e332b8e3ffff328739839cc36b8e399af0078786040070003800c700703103f0f0f0f31f078f83ce3000078dfffe1e1e19c1f0e0f8639f81f0e78e333333287000380030000399a8001999800718cf8c67928e3800a
  | 3, 8 => 0xffffffffffffffffffffffffff800001e001e03e001f001c00000f18003fffc00000000000003ffc01f00000000000e0007000600007335fff00ff00f000000000000000001ffe01e001801ff00f8039ffe0000000cccccd78c67c633c9471c6657e078787867fffffffffffe07c39
  | 3, 9 => 0xfffffffffffff87ffc3fcfc0fffe001e1e1e01c000e0f8601f81f0e7f03fffffff83e1c1f0c73f03e1cffff8787fff07c383e18e7e07ff9ffffffffffff007ffffe0ffffffe0000000001ffff0000001fffff03f03c3ffc3f83e1c1ffc7ff03e1c8000000000007fc03fe0f8000000
  | 3, 10 => 0xfff00000001ce60e730dae38e6000000001fe1fe0000007c0001ff07fff33ff33c739839cc36b8e399afe07ff87fe7fffffffffffe07fff000f0f0f0ce0f8707c31c0000073f800000001fff00000001fffff00003fffc00383e1c1f0c73f0001c00000000000e73073986d0000000
  | 3, 11 => 0xfffff00ff0ff007f803e0000fffe001fe01fe1ffffff007c0001ffffffffc03fc00000000000000000000066006600e00070006071c733500000ff0000000007fc00fff0001fff9999995c1f000e0031f81f0c7803ff03fe3fffffffffff803ffffffffffe047fffffffe0c7ffffff
  | 3, 12 => 0xe00ffffc08ffffffffffffffe07e001fe01fe1ffffffffffe0000003ffffc03fc3ffffffffffffffffffff80006657fffc00006d0007fc1ffffffffffe319f18cf250000000001fffe66a0000ffffe4bffe00fbf03c3c3c338fe7c7f3cf7f1fe7df1c7fffffd7ff33fffffd7ffffff
  | 3, 13 => 0xe38fffffff1ce67ffffffe38e67ff81ffe1ff9c1f0e0f8639f81fffc000000000073fe39ff37c0000007ffff807f87fffc0000007ffffc0e00fffffff00e07ffffffe00e07ffffffffffe3e001f001c00000f1bfffffffffc739839cc36bfff99affffffffffffffffffe007fffffe
  | 3, 14 => 0xe38cccccca1fe78ff3cfbe3fe7effffffffe19ffffffffe39ffffffffff333333c73fe39cc37f8e399a8001f9f9fb80003fc7ff3800000efc0f0fff0ce0f8707ff1cffff872001999998038001c00180001ccd7803fffffe3ff81fffffe3ffffff8007f807f87f8038001800007ff9
  | 3, 15 => 0x1ff00003f7ff1f80003e70001f80001fffe0000000ffff8000000003f03cfcfcf783e1c7f3cf7f03e1df1c7fffe650070383e00c7e07039000ff00ff0e0007f80300000f87e0000000001c1f0e0f86380000003ffffc00003fffffe00003ffffff00000000007ffffffffff8000000
  | 4, 0 => 0xffffff0fffffffffffffffffe0000000001ffff0000001ffe0003ffffffffff83e1c1f0c73f03e1cfff80000007fffffffe007ffffc0fffffc0ff8fffffff03f8ffffffe001fe01fe1fe00fffffc0001fffff03c3c3c3383ffc1ffc7ffffe1c80000000007f803fc01f00007fff
  | 4, 1 => 0xffffffffffffffffffffffff007c38e666666bc633e319e4a00000038e3ffffffc739839cc36b8e399ffffffffffffff33ff99fd71c7fff00000000001ce60e730dae380001ffffffffffffff00000000000003f03ffffc33ffffffffffffffe1f8007800780700038001800007c39
  | 4, 2 => 0x3f00000f31f0780000e30000780001ffff98038001c00180001ccd7fff333332bffffffffffffffffa80000000007fffc0001ff8000000fffc0c0c08ffffffffffffffffe3c7f99999f63fcf1ce61f7c71cfd7fffffffffc0001ffff0000000007ffffffffffffffffffff8007fff
  | 4, 3 => 0xe38cccccca1ce60e730da0000000001999800039cc1ce61b5c7000d3f03ffffff3ffe1ffffff3ffffff80000000000f83c7c1e718000000fc0fff0ffcfff87ffc3fcfc0fffe0001e1e1e600001f079c6000001bfffffffffffc000000000003fe00007fff8007ffffffffff8000000
  | 4, 4 => 0x3fffffffffff3f9f9fcf7bfe3f9ef1c7fe67fd7fffffffffff1c7fffffffff0ffcfffffffc3fcfffffffc70000000039cc0000001fffcc03fffffffffffffe39cc36bfffffaffff87ff87f07ff83ff8fffffc39
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4925555000494aa4a5400fff2abc493fe01fe1fe40ff207d0493ffff8030303020938049c0563803818c925555557fffffffffffa492021e9255554006deaa4a5400fffeabc925fffe0009295ffff801ffe55f89275403543fc80da40520927fffffffffffffc94aa4a555bc924a80
  | 0, 1 => 0xe92d5d5c086deab6f5558fffeaffffffffffff6deab6f57ffe49eac7fffffffffe4a55252aade492540124aad52afff90126540b924ffde9240000000ffffa4a54004924000493fe01fe1fe40ff207d0493ffff8030303020938049c0563803818f4068686043274193a0ac7e07439
  | 0, 2 => 0x6dbffffff0ff6afffffe8fffffffffffffffffb72affb556f6db7ffbffffffffff6f7fb7bfadfffefef124aa802a87f901240000124ffde200c000c0024201210148200e063ffeaaaaaa1b7bf494a801fff7f7bfffffffffedad56d6affec93d58fffaaaaaa86defd252a007ffdfde
  | 0, 3 => 0xffffffffffb6f55b7abfff24f563c71999999469c834e43b5c41c8c4927540354090804840520927fff800555555780002dad5ff80000216dbff55ff0db4aeda56a0fffbfbdffffffffffff6affb57ff6dbfffc803000300090804840520803818fffaaaaaa87fffd252a007ffffde
  | 0, 4 => 0xc92d5d58086deab6f5558fff6afe493fe00aa1fe40ff20000493fff9a4b5557001b5aadad5523fffabffffaaaaaa8494a80000004924a80b6daaaafffb6b55b5abff000d543ffffffffff6deab6f57ffe49eac524bfffc0009081252a522491000fe078787865278293c1ae7807831
  | 0, 5 => 0xb6dffaaffffffffffffff6dbfffe924aaab55e9295494afffffe557db6d555554000000000002db6fef4925555557c94aa4a555b924955e1ff3f3f3f7db1fed8fea71ff1f9c493fe01fe12495924ad409252a03ffffffffff6f7fffffadfffefff3497fffe0012102dad4a45927031
  | 0, 6 => 0x249aaaa550494affffc004929541249555555e496ab6b57fe0008084927540354090804840520927fff800000000036b55b5aaa436db57fdb6ffffaaf9295494aab79240000493aa01aa1fe406d20290493fffe0020202020938049c0561001010924ff807f87f903fc81f4124ffff
  | 0, 7 => 0xfffffffffffffffffffffdb6d543b6dffff55fb7bfdbdfd6fffe557bffd55555424a544840522492550db6ffd57fffffffffffffb6dfffffffffffffffffffffffffdb6d5436da0001fff6d6a00007fe001aa07fffffffffe4a55252aade4925402497fff80024a576f7e007ff955e
  | 0, 8 => 0x249ff00ff0ff207f903e8249fffe0000000000dad56d6aa90db6d5ff6d803fc03c037e01bf05f6d8000249552ad507f903fc81f44922021db600ff00f00df806fc17db60000925fffe0009295dbdf801ffe557bb6f5757563ffaadbd5563ffffffb6daaaaaa86da55252a007ffdfde
  | 0, 9 => 0x2460123014860060632480000001ffff494a80092480036d8abfcabf6f7fb7bfadf6d80004925555557fffffffffffa492021924ff0000f49957f900172492afd6daaa00aa1ffff494a800db7ff7bfff5757562dbd449c0563493550ffffffffffdb5aadad5ffc926aa1
  | 0, 10 => 0xffffffffffdb956dcaab796d9f9c00000000009215490a8001b6153a8030203020938049c0561803818a497fffd57a4a57fffffffff957fdb6ffffaafffffffffffffff6afe00155540009295ffff8009240080003fc000012401fe40000924abf2497faa80024a57fdaa007ff957e
  | 0, 11 => 0x6dbffffff0db4affffea0fffbffc925fffe0009295ffff801ffe55fbfffffffffe4a55252aade4925406497fffc0412702dbd4ac6922021e18c4c4c4824e01270158e28e66bffffffffffffffffffffffffffffe0303c303093e049f0573e03818c925555557c94aa4a555b8000000
  | 0, 12 => 0xfb6c0ffc0f24f5127a95ff24e063c71999999479cc3ce63b5c71ccd7ffffffffffffffb7bfadfffffef7ffaaaaaa87fda92400005b6ffde6db5555550ff6aa4a5400fffffbdc71999999469c834e43b5c41c8c7f03c3c3c3393e1c9f0d73f03e1c924ee806e81e100f080e4124ffff
  | 0, 13 => 0xfb6c0ffc0f24ff927fd5ffb6e063ffffffeaa1ffffffff801ffffffb8c30333028939849cc56b8c3818f207860784527029381ac7007831fc0d0d0d08a4f01270158f00f062925abaa00092956dea801ffe55fbffd5555543fffe9295523ffffef924ff807f85b102d881f41007ab1
  | 0, 14 => 0xe08ccc0cc834e01a701d8e00e462411980198078403c20390411ccd7f495555403b7ea9295003fffeaf124fa807a87f903b481a4124ffff0000000000000000000000000001ffeaaaaaa1ffff494a801fffff7bb6ffffffe2db816deafe3c93d58db680002a85b5a80000000006a80
  | 0, 15 => 0xf24eaeaeafb6f55b7abffe00e063249555555fffffffffffe92480849277403740f0807840720927fff8921515153ed8ff6c7f538490000fdbf5f5f5ca4f0527835cf2cf76a925ffff55e9295fffffffffe55fc927d403d439081c840d20927fffa497ffa80024a57ffea007ff957e
  | 1, 0 => 0xebaffffcca34e45b7a9daf24e463249555555f6deab6f57fe8008084927fc03fc3fc81fe40fa0927ffff49607fe041275493feac7db7031492f5f5000494af6fd400fff2afdfffababab1ffff6deaab1ffffffc002a802a83fc81fe40fa0001010a49002a800000000000004920000
  | 1, 1 => 0xffff5f5f5cb6f5527835cf24f563ffffffffffffffdbdfd6ffffff7b9270303560938049c0563803d58924ee806e87f901f480e4124ffffec0d0d0d0824e01270158f40f873d25ffff810dbd5ffffab1fffd5fffffffffffefbdd7deefffcf3ddafffeaeaeac5b7a89380ac7927ab1
  | 1, 2 => 0xffffffffffffffffffffffffffff2014141419c9f0e4f86b890080858030303000918049c0523803818f00646464512700d390ed7007031ffffffffffb6f55b7abffd24d543df6aaaaaa1ffdd494a801fffff7adb7feabffe4a55252aadc0025407e97afaf8676fd7b7ebae7fffd7f
  | 1, 3 => 0x240f000f00a4205210348200f062da5eaabe01dad5ed6ae91ffff5fe0020202021b7aadbd5561249010f006060604125009280ac5007031492ffff000494affffc00fff2afc925fffe000000092950012480003927ff03fe2db816dc0fe3803d58ffffffffffc94aa4a555bc924a80
  | 1, 4 => 0xfffffffffff6fd7b7ebfffe4fd73801818101049c024e02b1c00c0c7ffffffd5436f7fffff003ffefff7926060607927a89380aff007031492dddd000494abef7400fff2afdc01818181049c024e02b180180849277403743fc80fa40720927ffffffaaaaaa87b7e90120007f27e98
  | 1, 5 => 0x493f003f0db006d802a00491f9dffffeabfe1ffffff6afd1ffffffdb6ffd57fc3fdabfed5fa3ffffffedb7fffd57edeffffff5bfff957efff555555fffffa4a5417fffffbdc0181d581e49c024f52bfc01c0c78431313020b38859c45638e389afffffffffffb7ebdbf5ffff27eb9
  | 1, 6 => 0xfc0f0f0f0ce4f8727c35cfc0f872493fe01fe1fe40ff207d0493ffff0030302020938049c0563801818924ff807f87f903fc81f4124ffffdb6ffffaafb6f55b7abfff246062000000155e000000007fe0000004927feabffffc81ff6affc927ffff6deaeaeac127009380ac7b6ffff
  | 1, 7 => 0xfff5555550ffffa4a5400db6d501c01818181049d524eaab1d25c0c60020202020938049c0561001010f497fffe0412702dbd4ac79270316db555555000000000000b6dbfbdffffeabfe1ffffff6afd1fffffffaeb7777329f7bafbdd76bfffbbf9207800780721039081a41207c39
  | 1, 8 => 0x69add55cc07d6abeb55c8fffeefe493ff55ffffe40ffb57fe493ffffa4bffff0200201252a0424920007ffffffaa8494aa4a54004924a806dbffffff0ff207fdabe8b6dfffe925fffe0009295ffffa91ffe55ffffd5555543fffe9295003ffffef2497fff80024a57fffe007ff957e
  | 1, 9 => 0x492ffff2a7494affffea7fff2afdf6d81ab81049ff24eaab1f6dc0c7f4bd7d7c33b7ebdbf5d73fffebfb6dffffff8490024a55504924a80600c0c0c0024201250148a00e06236c7e7e54fb63fdb1fd4e3fe153924bfffc28d252bffff28fffcabf4920000007804a800000b8000000
  | 1, 10 => 0xf00e0e0e0ca4f0527835ce00e0636da0001fff6d6a000056e001aa03b6f5757560938049c0563c93d58f1064646451a720d390ed7007031e10ccccc0824e01a72158e20e062925fffe0009295ffff801ffe55fadb7feabffffed5ff6affc927ffffffaaaafffffffd252bfffffffdf
  | 1, 11 => 0x4a80254004920000493fe01fe1240092005400012a03db70303ffedbd449c0fff803d588b69f951fbed8ff6c7f5386d8fceefbddddddaffeebef75dafffffffb6c15fe15e37bf1bdf96fb6c000071ccccccd70c67863389471c66571c62626241a7209380ac7107231
  | 1, 12 => 0xfffffffffff6fd7b7ebfffe4fd73ffffffffff6deab6f57ffe59eed7fdbc3ffc3e93dd49eed7fcd3c1886d9f9f9f86d8576c7f500ff8fcefffffffffffffffffffffffffffe925fffe0009295ffff801ffe55fbfffffffffedbdd6deefffcd3d58db680007ffdb5a80001ff8006a81
  | 1, 13 => 0xe92ffffc086deaffffd58fffeafe925fffe0000080b6f5001e4840c0000000000000004840520000010c925555557804aadad5ff8000021249000055000000000000000950000154015400000b6207d00000084002aaaaabc90816d6affc001010db680007ae5b5a80001ae0006a81
  | 1, 14 => 0xebaddddcca74ec3a761dafe4ec72925fffe0009295ffff801ffe55fb8030103000938048c0523803818fffeaeaeac7fffdb7aaac7ffffffe00eaeaeaf24e05b7abffe00e063d2581ab81049c024e02b1e49c0c47fcfcfcfdf6c7fb63fa9c7fc7e75b6ff807ffdb5aa4801ff8006a81
  | 1, 15 => 0x6d6ab6b55486db6affb6c01ba01401bf00ce825b6c0003ffffffffffdad5ed6affed93f5ca497fff80024a57fffe007ff957edb65555000dbdfa4a5400fff2abc925feaa0009295ff6a801ffe55fba4b5757020938049c0563db7abfdb685057ffdb5a84815ff8006a81
  | 2, 0 => 0xffffffffffffb57fdabff924d5423fe7e7e7efb62adb1554e2da3f3bfffffffffe4a556d6affe4925508005555557800024a555b8000000fff5555550bef70421000f3cf7296da5455fff6d6a92157fe001aa060822222228f39879cc769041010f1c66666651e730f398ed71c7335
  | 2, 1 => 0xfffffd5ff8b6f55b703f8f24f5622da00007efb63f490ad4e1b63f3b6d80154000037e00950036d80007ffffffffffffffffffffffffffffff5555550b6f50020000f24f52000000000009295494a8009b61538000000000090804840520801818924ff857f9ff903fc95f5924ffff
  | 2, 2 => 0x249ff00ff0ff207f903e8249ffffdb6aaaaaa1ffd5494a801fffff7a492aaaaabfffffffffffd249010fe06868684727c193a0ac7e07c39f24c0eac0f24ff927fd5fe92e063fffebebeb9edfae4f86b9b49aa87fffffffffe4a55252aade49254077deeeeeed1a720d390ed7b27eb9
  | 2, 3 => 0xe49d5c0d5824e01270158e49fffe401880180058402c20290411c4d524bfffc03d252bffff05fffcabf1207800780721039081a41207c39492ffffaaf494affffeb7fff2afd249015501e49ff24ffabe9248086db40003ffedad44840ffc003550fffffaaff85b7aad981f47927ab1
  | 2, 4 => 0xe38cccccca3ce61e731dae38e66bb6dffff55ffffffffffffffed5fffffffffffffed5ff6affedb7fffa497fff80024a57fffe007ff957ee00c0c0c0824e01270158e00e063edbffd5fff6deab6f57ffc01eac6db402abffedad4012affc003540ffffffffffc94aa4a555bc924a80
  | 2, 5 => 0x492ffff000494affffc00fff2afc0000000000484000002900008006db40003562dad40000560003540db680007ffdb5a80001ff8006a81900a0a0a0ca4f0527835c4004043ffeaaaaaa1ffff494a801fffff785b4a8a8fde4855242aa9c00054076deaeaeac127009380ac7b6ffff
  | 2, 6 => 0xb6d0000ff0b6b500003e8000d502db7fffffe16cc0b6f57d1e49eac47fcfcfcfdf6c7fb63fa9c6d85406db006a804006fc032a086db0000fffffffd58b6f55b7a958f24f562db7fffeaa1fed5ffff801ffffffbfffffffffe4a55252aade4925407fffffffffedcff6e7f5bcdb4a80
  | 2, 7 => 0xb6dffaafffb6f55b7abff600f56292400aa0000095004a801b6c0003fff57575624a5401000424925404925555557fffffffffffa4920210000000000490aa4854002db2abc925fffe0009295ffff801ffe55f87fcfc54fc36c7fb615a807fc7e76db007f807806fc037e0bedb0000
  | 2, 8 => 0x249000055024200000148000d503249555555fffffffffffe9248087f4bffffc320241252a8524924000000000000000009080a40000021000aaaaaaf00005b5abff0000043ffeaaaaaa1ffff494a801fffff7924bfffc0012401ff6a002db4abf3006020600123009180a47007031
  | 2, 9 => 0xe28c0c0cca34e412701dae00e463248000001e496a00002be0008006490000003c037e009505d2480007fffffffffffffffffffffdb7ab1200d500c006d203690148249eafe493fe55feffe40ff357de493ffffffd5555543fffe9295003ffffef2497fff80024a57fffe007ff957e
  | 2, 10 => 0x200c080c0824201250158200e06200155540000000b6b50000000083ffffffffffffd5ffeafffdb7fff8001515153a48576c7f5386d854ee00c0c0c0824e01270158e49eaff249555555f252ab6b57fe0000087edbffffabedbd56deafffc93818fffeaaaea85b5a89080a45927ab1
  | 2, 11 => 0xffffffffffdbdfffffeb7fffbffc925ffff5409295fffffd1ffe55fffffd7d7d724a550120852492540000555555780002dad55b8000020fffffffffffffffffffffffffffe0010001000484024202900008084000000000000000000000924aaf7ffaaaaaa87fffd252a007ffffde
  | 2, 12 => 0xa28cc88cca3ce61e731da618e66bf81e1e1e19c9f0e4f86b9b01a087fffffffffefbdd7deefffcf3ddadb6d5557ffdb5aa4a55ff8006a81492ff55000494aeda5400fff2abc00155555400000b6b57d0000008524bff54001252bffd5003ffcabf00000550078000002540b8000000
  | 2, 13 => 0xffffffffffffffffffffffbef76bfffffffffffffffffffffffffffc00000000010422821100030c2257fffafafae7ffffb7ebae7fffffffbeccffccf3cff9e7fddffbee66bc93ff81ff1ffc0ffe07f1c93ffff9e7ff33febff99ffccfeb9e7fffff2787d787f27ff93ffaffe97c39
  | 2, 14 => 0x3f0f0f0f31b078d83ca303f078dfb7ebebeb9c9f0e4f86b9fdbffffaeb3377328f39879cc76bcf399ac925555557fb7ebdbf5ffa4020210000000000646832341486c06873fffffbbff5ffffffeeff5ffffffc8233223328f080794876882399a800000000024a55b5aa0036d957e
  | 2, 15 => 0xc33333330c308e18ce201c71995fb7ebebeb9c9f0e4f86b9fdbfffff03c3c3c3393e1c9f0d73f27ebf800000000020a55052a00269844a0413300330c30061802200411995fffeaabea1ed6ae4206916c9fae40fc3c3c3cc6c1e360f28c0fc1e375d6eeee651e730f398ed7bef77f
  | 3, 0 => 0xf3ceeeeeeffffffffffffebae66bffffffeaa1ffffdbdf801fffff7a493feaaabfffffffffffdb6dabf924ff807f87b103d881f41207eb9492ffff00008425f7b800f3c2268000444444a0000821144a0000000927fc8bfd7fc81fe62fb4927fffffffffffffffffffffffffffffff
  | 3, 1 => 0xfffddddddabef71e731daf3cf76adb7fffffe17cc4bef77d1e79eed400280028039081c840d20001010f5d7fffe653ef77fffeed7fff77ffd2fffff0ce4f87b7eb5cfe4f873df7bbbbbb479cc3ce63b5efbfffedb40003ffe4a540000adc002540000000000004814240a0000d8146
  | 3, 2 => 0x1c73333335c219610ca251c41910db6aaaaaa0000000000012492a03fffffffffefad57d6affecb3ddaffffffffffdf7bafbddffe9a6aa1fffddddddaffffbef75dafffffff249555555fffffffffffe9248087f4bffffc33b7ebffffd73fffebffe07828780727c391a1a47e07c39
  | 3, 3 => 0xfffddddddaffffbef75dafffffffb25ebeb419dbf5edfaeb9ffed5fc925540154000000000000926fef7bee6667ffdf7b8f399fff1c7bb5d80f0f0a0ce4f8727c35cfc06872000000000058c42c62290c30c4d7ffffffffffffffffffffffffffff3cffe67fd5f732fb99fd71c7bb5
  | 3, 4 => 0xb40f0a0f0ce4f8727c35c6c0f873e49d5d5d5ffffffffffffd25c0c7efb3377328f3fe79dd76befb99afe07d7d7d7f27c3dbf5fffe07c39d92ffffa0ce4f87b7eb5cda44043ffffffffe1fffffffffd1ffffffd8633333300f18879cc7238e399a800000000020845042200165955e
  | 3, 5 => 0xfe4fafafaff6fd7b7ebfffc0f87207e1e1e1e6360a1b0514605a0f18514cc88cd70c67863389430c6654925555557fffffffffffa492021b6dffaaffff6fd7b7ebff6c0fd7207e1e0a1e0360f1b0294007e0f18003fea8001252bffff001b6cabf0821111112e18cf0c67128410000
  | 3, 6 => 0xfffffffffffffffffffffffffffe925fffe0008090f6fd001fc850e124bfffea83fdabfffffa3ffdabffffffaaff87b7ebd9a1f47f27eb9fc9fff0ffcf6f87b7c3fcfc0fd73b6dfffe001ffffffff801ffed5fbffffffffffffffffffffffdbf5cfe078787867258392c1ae5a07c39
  | 3, 7 => 0x249ff00ff0be205f103e8208f76a28a000066b86334108c4a186332baebffff328f3997dee76bcf399af4078786041270293c0ac780703102d0a0a0f3120509028a30000501fffebebeb9edfae4f86b9fc9fae78e33333328f290794876a8a399a8c31999912e18cf0c67128e3844a
  | 3, 8 => 0xfffffffffffffffffffffffffffe0121e001e036001b001400120f19249555400000000000002db4aaf000000000016100b080a41043135db600ff00f0095004a8179240001b6c01ea01801bf00da829b6c000000088888950423863389430c2257f27d7d7d7ffffffffffffe97c39
  | 3, 9 => 0xfffffffffffffd7ffebfffedfffed81e1e1e01c8d0e4f8691f81f0e7f03ebebebf93e1edfaffff03e1cfe4f8787ae727c393e1ae7e07eb9fffffffffffffffffffffffffffe0000000000dad5494a800db6d57bf03c3ebc3f93e1c9fad7ff03e1cc920055007806fc037e0ba490000
  | 3, 10 => 0xffffffffffbef75f7bbfff3cf76a4920001fe16c4000007d0001aa07efb33ff33cf3dc79ee77fcf399aff6fffd7ffffffffffffffedffff900a0a0a0ce4f8727c35c4804043fb6aaaaaa1fff5494a801fffff7b6dbfffeabfdbf5edfaffff91a1cc925555557df7bafbddffa082021
  | 3, 11 => 0xfffff55ff0ffb57f903e8b6dffff6dbfe01fe1ffffff6afd0db7ffffffffd57fc24a552400a8249254030c66226601e310f188e471c733549200ff000004a806fc00db60001fffbbbbbb5edfa74ec3b5fc9fae7db7ffabffffffffffffffb6fffffffffffeac7fffffffeac7ffffff
  | 3, 12 => 0xfb6ffffeafffffffffffffffeaff6dbff55fffffffffffffe925aa87fffffffffffffffffffffffffffdb680006ed5b5a80000ed0006a81ffffffffffd39de9ceeb79a69500925fffe44a9295ffffc4bffe55fbf03c3c3c3397e3cbf1d73f0fe3df7dffffffd7ff77fffffd7ffffff
  | 3, 13 => 0xe38eeeeeef3ce65f7bbffe38e66bf93ebe1eb9c9f0e4f86b9f93fffe49222aa23cf3fe79ff77d249010fffffaaff87ffff6d2b507ffffdee00eaeaeaf24e05b7abffe00e063ffffffffff372a9b9556f25b2f1bffffffffffffffffffffffffffffffffffffffffffffff5bffffffe
  | 3, 14 => 0xe38cccccca3de69ef35dae3be6effffffffeb9ffffffffeb9fffffffcf3333333cf3dc79cc77f8e399a8001515153800024855538000000fd2f0fff0ce4faf27ff5cff6f872c31999998078403ca4391451ccd7b6ffffffe3ffabfffffe3ffffff924ff807f87f903fc81f4124ffff
  | 3, 15 => 0x16d00003f7921500002a70001500925fffe0009295ffff801b6c0083f03cbcbcb793e1cdf2df7f03e1cf5d7fffe653a763dbf4ed7f27639249ff00ff0ff207f903e8249ffff2014141419dbf5edfaeb89248087ffffd55543fffffed5003ffffff000000000036b55b5aaa42492021
  | 4, 0 => 0xffffffffffffffffffffffffffffb6caaaa001ffff494a801ffed57bf6fd7d7d7393e1c9f0d73f93f5cfffffffaa87fffffffe007fffffefffffd5ff8fffffff57f8ffffffe493ff55fe1fed5fffffd0db7fffff03c3c3c3393ebc9f5d73f4be1c800000000036901b480a4124b57f
  | 4, 1 => 0xfffffffffffffffffffffffffffe38e666666b8633c319c4a30c22038e33333328f39879cc76b8e399afffffffffffffbbffddfffbeffffc30cccc88a3ce61e731dae38626bffffffffffffffdbdfd6fb6daa03fdbffffebfffffffffffffffebf9207a8078076903b481a4124fd7f
  | 4, 2 => 0x2d00000f3120500000a30000500d35ffff9807840beb5391659ccd7fffffffffffffffffffffffffffc920000557db5a80001ff8002001ffffffffffffffffffffffffffffc7b99999f67dce3ce63f7c71ced7ffffffffff6f7fffffadf6da5507fffffffffffffffffffffffffff
  | 4, 3 => 0xe38cccccca3ce61e731dac30c443861999911479cc3ce63b5c70c4d7f6fffffff3ffebffffff3ffffff81205050518d83c6c1e518090000fc9fff0ffcfff87ffc3fcfc9fffe0001414146000012051460000003fffffffffffed5b72aadedb7fef6db7fffd57fffffffffffedb2021
  | 4, 4 => 0x3fffffffffffbfdfdfefffff3fdefbefff77ffffffffffffff7dffffffffff5ffcfffffffd7fcfffffffd74aaaa880fbdd494a801fffdd7bfffffffffffffffffffffffffffffb787ff87f27ff93ffafffb7c39
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 111 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 111 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 550 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 550 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 550 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 550 then wireAt i else 0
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
  | 4 => 2
  | 5 => 49
  | 6 => 631
  | 7 => 1317
  | 8 => 528
  | 9 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xad54d9cea3cbaf3d
  | 5, 0 => 0xfc925646fc3121e9fb5891cfedd89264eb894954e5c5f224e2df8d98dd7e99b1db1fceb5d70128b6cf70266fcc33905bc7b24944c5b8fefbbe93b5aebd2ab4e4afbd921cab5a80baaaa5ea67a5acbd189cca4318830a2a7d7f0015377db22b1e7abdde6c6f305f706ea12dfb6c45efba67579dff5fb25acf5db97f875d72e94f581489075111d9394bdd9dc94b79652d43fc7be23f76398b3ecd9dc12c6a4215267558af267116e3204152bb20296d591a30ea0710278d650d895fc7061ecb2402e96a74
  | 6, 0 => 0x17a4ec291681c81c1681c59215ddfa6f15b4f30415b0b138155da211151b2a3a14f59fb5148a05c41476ceed1470285a1452d02914503e0a12eabeb3124f1d3712174d3810fb0df010d5d3e60ff59d770f68b8ab0e32f5d30e2c02190d6ffdc90d616e7f0d3a9a2a0d02f5cb0c6a72dc0c3225bc0c04c1040bd8a8f30ab296ec0a31663009784a4808fc7f3b08567aec074f7bec0716356e0705201f06c00467065054100601729005baa06a05164261050ec96f04ef5d7804e0013604becb9e0463937903b52bee0354750003504ba4031bc9fc031b0e040306204d03021922026dcb8302330f990185147b014ad04801447b530136575800d9bfc100aba531
  | 6, 1 => 0x2b7a8e1e2b764c522af20c642aacf2b929fc16d029bc7127293e6f4d28e2c10228bdd32d2824784127e51a1c27e1bce227d0b04527a302752715a5eb26cc1f03264388bc2609c6a825fc5c7624e0ebb8247fe7722452cf6f243575d02407db732372a591236a83372368dd77233af7222324eae0229bec382281a701227dd52f227b3149221ef5d42160da9d215caceb209eaf1420646ae1205506d320505cc82002b2dd1f3e7e831e4f21d71d81b4331d48257f1d249e001cc012f41c6ac8581c5952511bd6a9a81ba9fd611b94123b1b1aef251ac52a641abb38911a61c0f31a36b2a71a049e2f19b6677a195996b6189b57901861ad4017dec5d817dc0441
  | 6, 2 => 0x3e2d860f3dde03ae3cb6b70b3bf7668b3bca9f273bb00b2e3aee3a683ad129553ab10e5a3a6b9dcf3a0f6fdd39e53e4039a68350397bc5c53915264c390300d938ee789738bfb55c38b4a69637e8a2b4376ff10a375b7e3f364bdf0a3572298c3567803c355e2e18354e20733518d2a334ff7c9134c0a29d34898c7e346d47b63463858f340dfc6033fcd54f33ebe160337b5dd2331e793132c01d7331d718c63147a6cb30c85e1e30c7179c3057ca0f2fdecf212fd202f22fa30fc32f7295872f1858b92ee974232e71ab422e60f2aa2e43f5972e26e0c62de934472de1f9922dd849502d6a87432d3dfe512d2a4ad72d23c8e82d1375a92d0f10372cafc09d
  | 6, 3 => 0x52435bb1520bbec151e35d0f51291b5e50a858484fc08e324fa708444f7ac4e34f0f4ec34ec45ac74e0507784dfad1664debd66e4de3fb864d5713c14d0290b54cb779874c94b2404c9460574c3b639b4c1561fa4c0f74c14bcfb4364bb93fa24b7f60ce4b7e58154aed39f34a8b5bb6490f17c148bed02048b0f7494878206e48628d5a4799ae3f4775479746a53bcc46a1b64f468fa78346174a49460606ad45d62c5b454e2c0b43f3925543f26e0743e8a46443e24c3243a12e57439de46a42efe5f142d6994c4288980741f62bc941dd343b41c3ee014155a4da41556d41412c854041052d75404ae85840431bf43fe597f53fe5408c3f8761713e69ed70
  | 6, 4 => 0x6a8add526a79a86d69f55654694fae93693ab68e6889f7aa66f16155667d037965c21726659e9968650d648e64d4e9dd64b75aa464afce32649ce4a76489f5e1644ca90d6437fc4e63b385e66389f13062c143e66299f85b6293b15e603e5e1f5fb4b9e25faf81495fad4cd25f8409ae5eab39865e7eb95f5e07110d5df33d7b5dc555465d26d8955d02a4965cd8c3a45bcd29685b7c98a75ab4177a5a950a075a84da6e5a7a1e6b5a4c32f75a39d7925a1c400a58d3650d58b7713958b606a4584d19bd581fcdba57fa7da557f2c3915712125f56cd074956347ca155d3b33555a41e6f5580e78854b7657c5493695a540f820f5386e24f52f63e95525ba7df
  | 6, 5 => 0x7fb729ae7f31ec2f7e7e89477e4114e97d0baad57c9016aa7c03d1807b8fe9177b7eaf3d7b018f4b7ac037177a6bb2e57a261ce679f3389478fbb422789679df784624e77826510977957f0f774cd5c8772d791576d1e14e76cae02d769e6ed076128dff758796067550830074c8a7b674c67ebd74bf2a6c739221a9736593627330a1ff723a369872246f14720702d17123ebd370f6bb597085a6f570840884704a3d737045fba7703d7bfb6fb074a96f9564ab6f59ac3f6f39b8c66efed6446e10b1d66dc018bf6dbe8b3d6d98f4416d7583aa6d1e15306d07b5ae6c9f88616c9e3d336c99b38f6c7f18436c072b7d6b49f37e6b0e289b6af88b7b6aee308f
  | 6, 6 => 0x97783c5097776fdd97419e7a972bf55f96c5216b960484d795ff28a495e5c63295bc6fc995a67ac8959aff4495906e86952292e69503cc8d94f07ad094aa2ed99401d6f793c5a5ea934891a4933c837a930080e792b1cd1c921c3a2991cdb0f49103ece790eb8a8f906736f78f4254b68f35d59d8f2eb51d8efee7dc8efb916a8ef74f9e8e61c8a08da68c9a8c977c688c8170268bb103c48a98fbfa89ebde8d886d93bf87bce2e3874ac22a8649921f856e57528544d58785369dbf8533528784a25f6384628990843eaa5783c89b8a83a9e33f839c42a28363335e83555c0e82d0c826827826e3825f4ea9820476f181b2c8408176ef8d811d48d48007adf8
  | 6, 7 => 0xb4ff8113b4cdcd0db468e161b3280b90b28fc814b1b2af90b140b3a6b05ec419b00c6455afb28e18afae4c4caf73cf8faf3fb279af056e46aebfae0badb14ea1ad1bbcc3acd4a9bfabd03d8ea995415da959a536a78416aca71ee7b6a6f0d122a68250c3a670e93da58c0d85a5297a3fa4a48168a49db220a4466341a4315785a4051e8ba3e97adda39e86e1a347753ea30ded96a30037cfa2cd605aa1c2a3d8a1a827b2a14658c3a14527fa9f9c75c39f7e01499e30a0099dcadcf79dbcd43c9c152e959be9def69b7d14f19b3359b79b19d9bd9afc38d99ab8ef999aae3b4a99d7381b99b7a00e9906f24d98e48e94983da399983b066f97ec637e9796fbc1
  | 6, 8 => 0xdc065e25dbc8c1aadb6c3661dac8e3a9da970d0fda5fb1e0d8acaa62d76d371cd7518c06d70eeec2d675a10cd5fac279d537dd35d433ae38d3d62db3d2be05b4d23b298ed1672bbdd1411c0bd11bd1bdd0888e97ceed3f2acce8bde8ccc69569cc06da9ecbac0d68cb9361a4cb568e85c99a2687c855ed29c812f23ec77cab18c72efdfec6f9422dc6b3c1fbc640c30bc5da5cb1c56749d1c5046d64c40e01fdc3dd9fa8c39c4a99c389ae65c34f7e96c2eeb628c21e08d8c1d316b4c1bebd9cc173dfa9c0ca3b1cc0c5ed4fc0b43ceabf4ad309be96daa1bd1b5e67bc13787dbc1309f3bc07259fbb618e87b7c45840b633e61ab5a7777eb58f98e8b50f882a
  | 6, 9 => 0xffbe7fb3ffa850b3ff18f50ffc7dfc51fbf7f895fab02947fa01a82df978fdbcf72b1146f6130dd9f54fe77bf4ffb9b3f3d5049df28af4b4f222ad54f08e7ec3f052c3e7f0187fb4f0027372efa61765eed712c4edfee4a9edded83cece86cd5ec9c9796ec54d1f8ec10b77aebe3791ceaf873b0ea8060d4ea67420fea5eaae6ea2c039ce9c68387e96e6d6ce95f0136e95359f5e913aef4e789ee26e7459f10e6bd9ed7e66d0646e64a82fee5d11708e5cc0cf3e4632b14e4371925e3f8e77ae227e5b4e059b8fadf8a4c61df743b54df09c0d9dde85fceddab81f4
  | 7, 0 => 0x6ec477606d0221406cb4f9006c0046706b7d867069ee0590693111506702c4b0640f026061fa530061b55f705fc727d05f79f4605d3068805adbcb605930f8e05809f570562d82e05561bcf054720d7053fd1390536ccb8052b3200050ec96f04efe59204bc7839046c56c70469870f04685b8d04639379044cf92904311bd203ecff4803d4191c03b6601303a8998803a207df0370ac63036d905c035079860320e637031ccbe502f837d302f6ee5302ed087102dfb56302d6e57702cc83560298677302830780025ec0ba0257115e0218019b01f2ab5901c0a2e7017cc7dc01701e9d010131ed00e3454100df4cef00ddacaa00c98b41008d077d002d86b4
  | 7, 1 => 0xcff68d80cd582ae0ca807f80c85d2160c51f0e90c3f7a660c1a8ae60c0f1ef80bff36ba0beeb3c30bd989630bb75b310b8ad0ed0b802fe30b6f40850b26de100b1cf3e20af567840aef37990ae9daa00ae799f30ae22cb80acd886a0a91bd830a797a7b0a6e173a0a61ec200a5779500a452a260a439f390a413a8b0a16b86a09d6dd5909d2ed6a09c35263099f6d8a0988679109882cc40975d7d209717e680959526e0909518d0908571508f2a5d908d919dc08d7ea3a08c240fe08b20ca80878cb860819df0f080ed2800802870e078d8fef077c03980777873807689f9507682a9a07538b61074f5184074ec019074491e0072f7f9a0703f3cf06fab429
  | 7, 2 => 0x15cdc5e315cbbab2158a5a4a1585e0cc1523662514e84c7414c20e4a14b6dbab14a2fcf7149d5878146ac20b143d22131416aabb13ecef1313bc826f13b00445137d159a133976fa129c1f4f1297dbf81288582c1268610c124f981e12373fbc12344f22122a507612244500122291eb11f60a9d11dcad8f11bf12531184775f1130462f10fe772e10e7aa0c10d0e74110b46cf910967d65109319551090d493106e26d4102eaf760fd4a5750fd0eae90fc78a690f7709dd0f6354fd0f3ad1d20f2023d90eba29ad0e9bbe830e8b8cce0e7c9bcf0e623ed40e49a7e10e3a65150e1cc3380db3ecf60dac57240d9a56f70d69f8b30d3721ed0d279f170d05d0f3
  | 7, 3 => 0x1dad68741d6063d91d3f06c81d3650a61cbc460c1cb242451cadccc41c76082a1c71e4881c33c5701bf9dfd31be5404a1be0f1111bcad3701bc4a2331bbca6341bbbfe191ba9698d1ba1369a1b86d9071b61e0a31b0c98891ae869901abe4abf1abab8251aa030a61a8af6b41a74c3591a20c47019fa848c19f6988819edad7f19d25a4c19d0ecac19a3b797196e34a2193a807d193520121931313f1902c96318fa936918e4ea4e18c8168418b6bc66185335d2182d10ee17ea28fb17d0b1b817b81d93179a8b2e1776e90c175808f01749637517252f9517115e6916f6858416db87d5169622a11683187b165ad6cc161492b9160187df15fc2c4415e7beba
  | 7, 4 => 0x267f747326692377265d76572616ccf42604df5825fb628a25e1be8e25d052f325ce221c25c807b9258c2721256bfc3f252993fe24d0ce1324c6e28524a7126b24723869241bc256240fea0123f9879c23f4142323d89a0723abb3e7237cdf752347e6ea2341c0f2233af72222fe1ce922ee679722e8322522e324e622b687de22969a1522776461226d89732233433e221de1df221d0249220049b521ea6987219552ae2165feb721355dca20ed85b020e5525020cdd00120cc771a20bf63c920b904b820ae554020a9d5a32086e9f02079691420404435202fec441fe542131f83d1e61f49f7551f4709081f39f1401f37327b1e7eb14c1e7632cf1df15072
  | 7, 5 => 0x2f890e292f24dae12ec1ee9d2e5e87332e51cea52e2d2bb72e17c79a2dc2b55f2d9f33e42d9ecf902d964cd22d94e5da2d926b132d8fa4172d7813492d3c4e342ce636622cdd6e902cd3970b2ccc94c92cbc209e2c5b9b5e2c2992942c25ca3b2c183dc92c0bc31d2be875e42ba205482b9b32122b87e9732b4fb9e82b2ee6b12ad765462ac0ddcb2a9d14172a97ccdf2a8bec682a4b17672a4ad19a29ffd1d629a94a66295b615629539c7b28ecd37628d669cb28a985ec28a59e022899f5ac2891e9e22823bbeb2822d25f28181b2a28124cda27a587dc279117b5278bc27427893e3127780b052763609f26cb330626c7b76426c41248269b937e26921873
  | 7, 6 => 0x399419c339573dc039445d59393e2975390fc9263798d139375c31ee3712741736c87d1936bae81436b8760236a54b32368d36983686c1fc367e9fd2366f70bd36572386363db5123621d6503610934135af8690355cc05535179ab535001e8d34ee810e348d50cd347febe2346d47b6343ade3b33f5fcc533e5cd2933d3543833b68d4f338cd1a7335a973e3347b6d53300750432c021e832607e9c320b3f6d3204fa4d31ee417431ddb2e431d426d331cb1f32316ec9ce31554b2230fdb59830f8a76830e893b330d028c330be633530b7f1f0309f5c5330885a07304f8ee2302e068b30166e86300dcf043000c3ad2ffdb8462fce003c2fca65242f8a5a37
  | 7, 7 => 0x43dcf02d43c02be143beafb742fabb9242d1484942aed54d4248d2cd4210592f41f44663418dcb0d41556d41413f3aa64128b85840b0f8cf4062af31404c565040106cb43fe87d793fd65ae43f5f7c4b3f4799b83f2abd0b3f0ca2f23ea0d5ee3e9e3d9f3e87bd2c3e61e7e03e5784fc3e416e883e06d4c33dda2b833dcb5fbb3da1925e3d9a7f083d9558c63d79f0be3d4b42323d1524cf3cf1a6fe3cf115933ccbed2f3c94d2bd3c8db4783c3132a73c0ba7ee3bdd40a63bc32dcc3b8b09733b7246d03b56b80b3b3282743b1f020e3b161c453aee77d83aa6996f3a9041623a486f223a382cfe3a333ad63a2d5f243a14a5ed3a1361173a0ab10739b58883
  | 7, 8 => 0x4ccfb0684c9f72924c4ac2b94c44d0584c3be6884c24f2014c22658c4bc22b444b96cca04b7d54014b4d97c54b39864a4afd6da54af6c6034af5abfc4ac5b9a74abd17144ab3b23d4a62d42b4a3c302949f3b1cf49d8bf494982a83a495d7fa149485ef2493d405f4931794e4928fb5d491ea3b248f4b38e48f03d5148eba98648e27d6448d1af47484bb68b4843f1aa47d0da8747b2381747af64b847822fb446d50fe246bbdc06468b8dc14656dbd34653db0b46401453461529fc4596d49d4567e38b4563981445553f884516d8b544ea75fb44a83e8944a53e48449cab7f44834c98446036eb4434ab204424224d4418304543f6ffd143f68e9f43f2c6d1
  | 7, 9 => 0x5843081a582e95fb5815251d57e3f66c57b3b76857896fd05744e28d56e883d356b3e7e056875f76567627c1564a25305627727b5624262955eca32755db901b55cf124055a41e6f558bea72557fd92255673397552517655497707f5496ff66547a41505476faa3545d04a753f4d42853bf626a53b5266e5386e24f52f635d452bb119b52185da451b27c0b5189c43851588a915136474e512eb99051133db95091884c5070bf8250677d8e503fd8fd5001ecd54f9dc3754f9b58fd4f7c41694f794c924f55e7254f52c2784f3dc68f4f2eb7bd4ee7563d4ebd87044eb01f0b4e6f646e4e50438c4deb8f024db334394dabed604d7307324d3320ad4d2bcbe8
  | 7, 10 => 0x63902cd5638018206338a24c630f3999630da5ae62d50a1d62ccf2c4625000bf622ef63a6212ade961c90b8661c698546147bfd96143415060fa26c460f3955360c2b5c860c1d93160b4ef9f60b4e28160ad96c6606f83746007cc165fbe19a35fb94ce95f7e12cc5f76212f5f2c42f95ef28c9d5e99d1705e9884db5e849fe05e7703d75e2372055e1e3d015d81b6995d2a089a5d10b1c75c8581a55c6a0cde5c37febe5bf87bce5be9bf4c5bd210fe5bb1851f5ba1adaa5b5bdba75af9d14a5ac5551e5a659f515a44c58d5a25d20559dd2bdd59c09adf59bc9aeb59b7fcc059b2f5d35969f0b45966002a590a8ab558f9c31958d2fcee58ae9e8f58854e19
  | 7, 11 => 0x6f61bd9c6f58f7c36f57ddfd6f4ed3d16f14064c6f124c5b6ec677196e41797c6e3e3e586e295eb96e15dd3f6e10b1d66def1a866dc9ac696d8cb8586d463c936d309e626d00f4e16cc13a4b6cb4bfe26caaddd26c88d6456c3955c36bea76b46bd0b19e6b73ec236b5e28d56b4b174a6b24d4e16b1de3326acca3e36abc5bd46a7398016a2a848269df908669840b4f694b92c26889f7aa687693c6681506ba6810f87c67d40c3f67d0742167ad94e7678c0c9067886c83675ce0b867536c9b670dd881669afce266667cac6660b8af662ec6246599a71c653df4866510b8e264fdcb2864e5f84864c7305b64a7e10a6400dcad63e0daa363d7187c6398058e
  | 7, 12 => 0x7b56b3577b4e4f277b4e07a07b2d3ed67b205a2c7afcca467acfe91f7aad95277a8ccb757a7fc8707a3ecb9479c677c7796f777578d1f4b478bfda4378860f827856e10178167233781665ba77fac50477f6f1ec7708dc6a76b79a6b76abe47e767f722f7668473876547652763e52c0762e030576163cae75f6368475e3473375b65fd3759330d2758df98c755bd4ce751a0d7c74f8af7d74a16c39748879d9744efcae7429f33474262cd673dba24373d834ca738729f8736600f473659362730835df72d5e80772c5d43972a9d8df7265fc27724d347971f90e8a71bb6861718bcff3715f0c54709007b370607915705255ab703e554a702b84c16f9f68d3
  | 7, 13 => 0x87f5ddf0879cb8be877d3a36874c44de8731f97d8698f625868e90528676cf718622a2d985ad787d852758b684e01c0984c8a23184a63bd9848b61e2846c584a8425e5d0841fb4a583d5cc5e83b5fb24839ceab8838eca5c8389f4fc836042e583076e65830757d182f6cf8d82e8211482cc02098273995582649a2082524c148201c19e81fec16481f1649781c22b92817774a2816145a28114bdd580b6862c809a223980637ef57fc2eeab7f6e3ca77f6747c67f570ff07f31ec2f7f24fdb47f16c98d7f0181c57ee6df907ecb9a337e89b94e7e36f1407deab6337dcb65a27d7330017d662cfc7d5d0bd67d5410fd7d4e079d7cf842807bf5e21c7bc7bc8f
  | 7, 14 => 0x969ecea09670d66b966adc7196350f4496333b3d96306b77960e62e59602715495faf2c595dcf3a895bc6fc99539aad994a40e8994a3122a9439a8659408121693da54a1939604c392824f8b91f2577891ed170d915194519127c9dc9113a2ba90f2d9f090ccaa01908f69f19067aa98904ad84e903d23ea8fe4f7088fd2a5018f42a3bd8f338dec8ef38f198ed7b53c8ec881858e2367cb8d9a8b918d86b0a18d55c31e8d31ab898cec40758cbb457b8c8bc58d8c711cae8c4f20c68c1c3a878b7232308b313f378b1cc0208b00c48f8abe4a978ab5742a8a6c67b38a2b7039897f8563896c9c9e890870db88f3d1a288cdd0f988c27626882df267880948ff
  | 7, 15 => 0xa5df2d46a5a74b17a59aea1da5277123a4dddfcfa454e127a44c7dc2a4466341a357bc29a3448999a31f67a1a2ff17c2a2c013dda2b7fc6fa2991fa6a27c23ada23591f7a2100302a20951b7a1bba7cca1661936a11191f4a0ef45dfa0c06308a02c928aa00816c6a000b1c99f78bc5b9f1c46409ef5815a9ee8402f9e30a0099dede79d9d64ee049d0d0ebd9cb58dde9c8f7fe39c542b6c9c42dfe09c34ba409bf0e3339bb3cc369b279f519b0e5f319ad328379a89a54c9a7458f09a63a1d99a3a2cdd99ffa31e99f4c6ba99a96ef6999f42e99983301d993a630598e48e949820429697f5022497ee712497d9d21297d3674997c0d07d9791fc0b96ad3332
  | 7, 16 => 0xb96e7122b8a61ab1b8a4789eb846c6edb79c3501b7913a1fb78e6097b777c4cfb7411473b71603e4b6b87180b67ab347b665f7e0b63a59f8b5f12616b5a4d64fb4f6a55fb3bc974bb3394c39b3199e44b3017fb8b27b28f8b25138d4b2470776b18e2078b12b8a76b125cd7db0a26912b061e6a8b03607c1b011af5caf18598aaedc33f9aecf139eaec80526ae98a93cae68b58cae42d19aacf61d51acbe40f2ac65e7a8ac645fd4ac295b86ac013418abf60691abb50bbfaafa63baa9f41e6da9cdad30a9b5e602a9a8db96a9a7475ea93de178a8814ea9a880d6b7a7e5a264a7df69cca7d16fdaa7a52599a78de538a710465ba6daaecca699e0a7a638dc61
  | 7, 17 => 0xc6a43e67c66d370dc66641c7c639282cc5fba838c5e41ea5c5a4c6f9c59b4121c55a2346c5115d2cc5046d64c49d066ac4418cf6c439c78cc40e01fdc39891ccc3613a05c35f9b58c283dc0cc277d0b9c242df56c22af8a0c21e08d8c21db6f2c19019f2c184400ec14785d5c0f18e98bf5c7acabf55d6cbbee0b8f1beb67797be642babbe5ac951be3d9a8dbdb05b7abda6d551bd72dfcfbd5007a4bd3a3532bd22ef2dbcf7090abcdce5bcbcaeb2babc87c101bc708fb4bc62989dbbd9aa7dbbcec2b3bb8d5eefbb892955bb34bab4bb24627ebace1b3bbac9d606ba96b3b6ba8c7b43b9c5edefb9c143e4b9b1511cb9a4f6d3b9a197a3b9a15c75b98be5c4
  | 7, 18 => 0xd8ec1a34d7b78622d739dc77d720df28d670622cd66d17e9d64c5e49d5dce761d5d08829d5c28945d53de5ddd4e71ac7d4a27a0dd4872c3ad46ae8b4d43ee6d4d4149cced3e17c61d3b0f850d39c51fed29050dad28a48fcd25ed2d9d1f318cad0a0df07d02f862bd0076af0cfb0fed3cfa4cb5dcf8df9ecce4da72fce442986ce229952cdd53e1bcd9d804ecd88a925cd3d5fe9cd3421fbccebe8a9cce12fcccc77db55cc6645b8cc493475cbd7cb9acbac56eacab649b8ca2c5f04c9ebfcccc9d2db97c9c89719c952a32ec8cf80afc8a1028ac871f6cbc861f688c85c2247c812f23ec7e261f9c7cfe52cc772c1fac7244e65c71ad989c6e2328dc6ba2a7f
  | 7, 19 => 0xeca7257eec4ed445ec3a0630eb28e637eb1eb0d8eb0a9791eaf3ab7de8e4a77be8e23e30e892bc86e7f6cbebe7d9c208e74cfcefe6ec0f69e6b284cee66dc293e668c321e618b202e520ea3ce4b06ecde4802607e463942de4431c4de3fedb01e3c547c2e234d57ce227e5b4e20e9720e1d37476e14ef3e7e0f4334de0dfee4be0cf0ae9e048e963e02b5e22e00c8ad9dfe4638fdfc005fcdfb324b3df7e4a35df5d562adf4da885df0dc7fededfcd84de83f0e0de45c8d5de0dcec1dd56a91add44f996dd0386cadc8733d7dc450630dc1e7956dba9b9bfdb9cb6badb57c61adb20dfa7dac79d07da706628da5fb1e0da415f24d99360abd9335404d91d47c2
  | 7, 20 => 0xff897d3bfec4cb6ffd957a82fd4ed672fc792c06fa7a216afa195623f94e73fef905cab7f8bae7d6f85763bff7eb3a93f74ad84df707a615f6af565ff68c45c5f6819ca5f5a6ed2ef578bfcdf4ad077ef486c1c2f3c3a3faf279b75bf18fb9f8f076dea7ee9f484bee9d5c85ee5db8d9ee587d50ee573222ee42a838ee4252e7ee3f4de3ee2a3fbaee092ebfedc4ae98edaa811f
  | 8, 0 => 0x1134d98b113370611130462f10fb98ac10bf01891082a12f1069f2810fd78a7a0fc3b1df0f3fa5900f3ad1d20f3808bd0f1efb710f0eb80d0e5a47ce0e0815b50d82bce40ce9471e0c773f860c0d30c80bfe0a830ab35a530a944c7d0a7084620a39349c0a165c0409de22d109cffd8209362f25090539cd08f35af2089092cb083550080833f08107db97c807c4f17b074f5184069910f8068a02260611f02b05dedabf0542e9eb053879fc04d9263804c063540449746d03b7b6530335e21d029f3d03025d084f02364b0c02211b0c02073845017be39a0164f91b0149a9e5012c952501203cb5011ae94c00e490f200e34df100ddf2a30079ee1b0028e6e6
  | 8, 1 => 0x29a87ee2298a64c92946da2728c93b4a281f543527b71d74279654aa2788a41f2770017725c7729b254a64ef24ebbc02248ae7172406283b23c8f7f1237cdf7523771c9923511c7e2337f35b22a83ace227957f722628db6224ab559223364cd2161c55120fe59dd20d53b2f209f67772073dbac1f714bb31f233dd11f1de2f31dedaf2f1da0ad9c1d6cc1251cca14431c4f9d401b5837d81b3c369e1afe2ed51a0a904719d9378519adf713194af0fa18f69717179e92531795e89716bebe4f165c071915d5932115c9f8f41526407d149d5878143b447a1416aabb13f1825713753dcd136fccfe12dcf80212859ef0120700081203cd3d11f56dd811aa665d
  | 8, 2 => 0x404bf1993ff68f7c3ebff62d3eaffdf93e95daab3e8e344a3e26646d3dd5d1c13d79f0be3d5b38783d4653de3d421e443caadeff3c82caf53c5548163c4fa8a53c1a0eb13b7a38d33ae53f653ac240543ab903833a93fdb63a5d6d8d39def1f939b588833958a0f338e13390378e462f375cae673739210536b8da2f367490733665029135758c3a353ad8eb351a71ab3517af4534f24128340a2dc333c6600132f7a62632ebe77731cd2cc231caa44b315793512efa42272eaf12402e4d59812e1d54c32de250752dbc729b2d894d6e2d8692982d616a342d3e919c2d0125432c1b908a2b6edaf12b61d0852aa02e0c2a709c152a4383fa29cf964b29c14690
  | 8, 3 => 0x582c6ced581bad7157897d185709eed657071c3856f6dacc56cab36256be7b5a56bc14ea54c439e7547a381d544945c952d9dbb35259d3f651e4efb55169f3c25146eedb50f2b44d50a4bc874f8c4ec84f7b8cff4f47666b4ee79c974eca5aec4ea4dd984ddd2f934d654bd94d1f0d0a4c197ce34b8bd0864b77e89b4b4f885c4a225d604979bcf2491ea3b24917934748729a87485d335648262bfc47e83f48475dbbe84732c7a14719203d46710d20455186bb44474d2343ef3faf43ce3f7143cc671743baff44437784f04328eb014319324343007ac442a966054299814b4273a13c41ee016441ce8a6741a5e61040fbaa5140e84f8e407127ea404f1c0b
  | 8, 4 => 0x6ffb47d66ff842d26fe334a96fdeeb236fbcfbd86ecdba586ecbe70b6d9071996d5aa46c6ce1db266c6fb5386c3fb0cc6c21c35c6bdfc9916992b6f7696c7d4d6905f1de687be4eb686b79bd670c27f966849277661c891c65b7cff0659bd6d4658d4dec657e3cb1653f8376650d018564fe0ced64bf7039649c97a1645167ba63e0daa3632cf89862e4a824619d587e611f4c9560e28372606bdc575ffebdc45faa0f485f0aed525f0070025efc72495dfdfb1f5d2578a05cd9d4965c4f4d0e5b642e405b4549cd5ad63cb15ab1743c5aaf22835aabb59f5aa50f235a85d80d5a718fc259edaa7459e10fc75985c237592756c658d9d417586cdc5d583fe4dd
  | 8, 5 => 0x90bff9e99073265d904481bd8fd5b8278fac9e2b8f07ff298e6174548dbb17a38d4cfa1f8ca08ee28c958f378c1c3a878af104c38a4c21108a31c0758a1e349e896c9c9e879cb8be85618e7785096e75848e733984515c62834f78638335bccb82d244e08245fc6c81a96b4a814747358059a2527fd0a08c7fb76cb07f4e6f717f3218677ddf8e827d7af2fe7d0011627cd1c3137c9d6db97c5fb7cd7c29ac4f7bf5a68f7b9511f57b42f7367abae5c17a7d51517a73dcc57a32246e7979534178bbf1df789c2ad678684b4e77cf2def775fe21d7656ba3b763fb6b175835276757c98e97506df3b744b2fc67432ac4a73f5bfea724d3479709f29e0706ee542
  | 8, 6 => 0xbbe65413bb8c1028bb73ec4ebac7e909ba0fad65b91526ddb873dd03b7687b7fb3a73663b359fd8cb2f317fab270e6dfb1b9b89cb1835a13af18598aae42d19aac905a35ac0707d9ab8343f3aa8f5ebaa918adf2a7b6a8d1a787170ba7451c10a707e295a6c36e48a595d4a4a44f8f04a381d7eaa34e479da31aba40a2856c09a11191f4a0486adba02f27be9fe86e8d9f665d639ed6f20d9e7fde839e6b37349ddc40279d74f3089c2db8489b27299199901fe59983301d9980045f99601a5b99563c299953801d973ed5bb95f6170295a5e4029575775e94354ce0941c9e3293676f2d92e0a5cc92271bc39222e770920cf37f91d4f78c91bc48de913f15cc
  | 8, 7 => 0xe548998ee4c69a9de37423f2e1b418c1e079795be02ff8c6dfdc66f4dec9a6b6dbcd82d2db9620ccdac79d07daaf06cdda67937ed9ce1a0cd886ad6cd7202886d6d9413cd58cc4afd5785759d2ef6187d2ef3c3dd2e7ae7fd220727dd1bae1c4d0a04b2ccee4c0d7ce88a557cdfdc547cd2c68a3ccaea0ebcbf52518cbc2a3a1cb82b72ccaea6e3dcacc134fc9eba3e0c93813c2c77f12c8c74fc98cc5d12534c51ebd74c439c78cc401c7bcc3c94e1ec35f9b58c35c2706c319c056c2f82f95c2838668c2054b3fc1a17268c188a4c0c13ca045c1162fb5bffa6377bf604b5fbf5373f7be46a967be447e4cbe137c31bcfc50b1bca76cc7bc493651bbec2fc5
  | 8, 8 => 0xff1600c5f8213c27f7e6f7f4f6ba45b7f6b1a46cf65a6128f0cb414af0c94cbfefced22eee43f5cfe9c11186e98d012ee7484ecae6ede709e6c9add1e6b6c017
  | 9, 0 => 0xbe137c31b2f317faa31aba409222e7707b9511f5586cdc5d15d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x84354803000000040101
  | 5, 0 => 0x40101000004010100000401010020084200000000000100000000010000000000000004010100000000010000040101001010c203003548020000200842000000000002000004010184354803000000040101000000000200000000010000040101000004010100000000010000040101000004010100200842000000000001000000000100430402030000040101001010c2030000040101001010c203
  | 5, 1 => 0x401010020084200001010c2030000040101002008420000000401010000040101000000000100000401010020084200001010c203002008420000000000020000000001843548030000000401010000000002
  | 6, 0 => 0x100000401040000000001000000000200000000010000000002000008410000000000000000000002000000000200000801000000000001000000000000000000010000040104002108020000000000000000004104000000000000000000010000084100000000000200000000010000040101000008410000000000010000000002000000e1000000000001000001210000000401010000040103
  | 6, 1 => 0x61000000000001000000000200000000000000006100000000610000000000010000006100000000000100000401010000040101000004010400000000020000000000000000000100000000010035480200000000000100000000000000000001000000000100000000020000000001002108020000000000000000000002000000000200430402030000000001000004010100000121000000084100
  | 6, 2 => 0xa10000000000010000000001000000000000000000020000000002000000000100000000010000000002000000000100000000010000000000000008410000000000000000002100000000000200000401010000000001000008410000000401030000002100000000000100000061000000084100000000000000000000000000080100000010c1030000006100000000000100000000010000000001
  | 6, 3 => 0x121000000012100000004010300000000020000040101000000000200000000010000080100000008410000000401040000004104000004010300000401010000000001000000000000000000010000000002000004010100000801000043040203000004010300000841000000084100000008410000000000010000000001000008010000000000000000000002000000000100000000020000000002
  | 6, 4 => 0x20000000000000000000100000401040000000001000004010400000841000000084100000000000000000000010000000000000004010300000000020000000002000000210000000401030000000000000004010100000401040000012100000000000100000000010000084100000000000100000061000000012100000008410000000061000000000001000004010100000401040000040101
  | 6, 5 => 0x210000000000020000000001000004010400000000000000000002000000000200000000000000000001000008410000000000020000000002000000000000000000020000040103000004010100000000000000000001000000000000000000010000000002000000a100000010c10300000000020000000002000000a100000000000000000000000000040104000000000100000000020000000000
  | 6, 6 => 0x1000000000100000000000000012100000000000100000000000000000000000000a1000000000001000000000000000401030000084100000000a10000430402030000000002000001210000000121000000006100000004010300000000010000084100000008010000000000010000000000000000e10000000121000000002100000000000200000401010021080200000000e1000000080100
  | 6, 7 => 0x100000401030000040103000010c103000000a100000004010100000401030000000002000000610000000061000000000001000000000200000000010000000002000000000100000401030000000001000000000200000000020000000001000008410000000000020000000001000000000100000000000000000002000000210000000000020000000000000000000000000000000000004103
  | 6, 8 => 0x40103000000000100000841000000040101000008410000000000020021080200000000000100000000010000040104000000000100000401010000084100000000000100000401040000040103000000000000000401010000006100000008410000000000000000080100000004010300000000000000000000000004010400210802000000040103000000e100000000000000000801000000040104
  | 6, 9 => 0x210000000000010000002100000000000000000401040000000000000000000100000000010000000002000000000000000401030000012100000000e10000000000020000000000000001210000000401030000000002000000000000000000000000000002000000e1000000000002000000000200000000020000000001000000000200000000010000000002000000000200000000020000084100
  | 6, 10 => 0xa100000000a100000000000000000000020000000002000000000100000000010000000001000000a100000000a1000000000001000000a1000000002100000000e100000000210000000000000000000000000001210000000000010000004103000000210000000000000000000002000004010400000000020000006100000000210000000000020000000002000000000200000000000000040101
  | 6, 11 => 0x20000000000000008410000000000020000000001000000000200000000000000000002000008410000000000000000040103000008410000000841000000040101000000000100354802000000000001000004010300000401030000000001000000000100000061000000004103000000000200000000010020084200000000a100000000000100000c1100000008410000000401010000000000
  | 6, 12 => 0xe100000000e100000000000100000121000000040103000004010300000000010000000001000000a10000000000010000040101001010c20300000c1100000004010100000401040000040103000010c103000004010300000401010021080200000000000100000000000000000001000000000000000000010000040104000001210000000021000000000002000000000000000000020000040104
  | 6, 13 => 0x1000000000000000000010043040203000000000000000000000043040203000000000100000000000000000002002108020000000401030000000001000000000200000000020000000001000000e10000000000000000000000000000000000000000010000040104000000000200000000020000080100000000e1000000000002000010c103000000000200000401010000000001000000e100
  | 6, 14 => 0x2000000210000000021000000000000001010c203000000000200000000010000000001000000000200000000020000040103000000000100000c11000000000000000000000200000000020000000001000010c10300430402030000000001000000000000000401030000040103000000000000000000020000012100000000000200000000000000040104000000000000000401010000000002
  | 6, 15 => 0x40104000004010400000401040000000002000000a100000000000000000000020000000000000008410000000c110000000c110000000121000000000002000000e100000000000100000000020000040104000000210000000000010043040203000000a1000000080100000000e10000210802000000000002000000e10000000801000000000001000004010300000801000000000000000000a100
  | 6, 16 => 0xa100000000e100000004010100000061000000000001000000210000000000000000000000000000000100000000020000000002000004010100000000000000000000000004010100000000020000002100000000000200000000000000084100000000000100000841000000000002004300420300000801000000084100000000000100000401030000080100000000000200000000000043040203
  | 6, 17 => 0x121000000040104000000000100000061000000000000000000000000000401040000012100000008410000000000020000040104000004010300000000000000040103000004010300000401040000080100000000a100000000e1000000040103000000000000000000010000000000000000000100000000010000002100000000000200000841000000040101000000e10000000000000000000000
  | 6, 18 => 0x84100000000000200000000020000000001000000e100000008410000000401040000000001000008410000000000010000000001000000000200000021000000006100000004010300000401040000000001000004010100000000010000000002000000000200000000020000000000000000000100000000020000000000000000000100000401040000000000000004010300000000010000012100
  | 6, 19 => 0x401010000040104000001210000000000010000000001000000000000000000000000000001000000000200000061000000040103000000000200000401040000000000000004010300000121000000000002000000e1000000000002001010c2030000040104000010c1030000084100
  | 7, 0 => 0x210000000401040000084100000008410000000000000000000001000000000000000021000000000004000000210000000000000000012100000000000000000000010000000000000000000000000021000000040103000000000200000000000000000004000004010300000000030000000002000000000100000041030000000000000008010000000401040000040101
  | 7, 1 => 0x30000000000000000000300000000000000000001000000e1000000000002000000000100000000030000006100000000610000000000000000040101000000000000000000000000084100000000000100000000010000000002000000000100000000010000000002000000a100000000000000000801000000000000000000000300000000000000084100000000000000000000000000000004
  | 7, 2 => 0x1000000000000000000010000000000000000e10000000000010000000001000000a10000000000010000000000000001210000000841000000000000000000a1000000084100000000a1000000040103000000a1000000000001000010c103000010c1030000002100000000000000000000020000000001000000a100000000000000000841000000000002000000610000000000030000040103
  | 7, 3 => 0x1000000000000000000000000000001000000000000000061000000000003000000000100000000020000000002000000000100000000000000000004000000000000000000000000084100000000000200000000020000000001000000000200000000000000000001000000000200000000000000012100000000a10000000000020000000002000008410000000000000000084100
  | 7, 4 => 0x610000000401010000000003000000000000000000000000000002000000000100000000010000000001000000000200000000000000000002000000e100000000000300000000000000000000000008010000000000000000040103000000000000000000000000000000000000000300000000020000000001000000000400000000000000000003000000a100000000000000000c1100
  | 7, 5 => 0x20000002100000000000000000401030000000002000000000000000121000000080100000008410000000000000000000004000004010400000000000000000000000004010400000000000000000002000000000200000000000000000004000000000000000000000000000004000000a10000000000000000012100000000000100000000010000000001000000000000000841000000000001
  | 7, 6 => 0x100000000000000084100000004010300000841000000002100000000000100000000000000000001000010c103000000000200000000020000000003000000e10000000000010000006100000010c1030000040103000008010000000000000000000003000000000000000000010000006100000000000100000000000000000003000000a10000000000000000002100000000e1000000000004
  | 7, 7 => 0x100000000010000000001000000000000000021000000000001000000000000000000010000000003000000000000000000010000012100000001210000000000040000000002000000a100000000000200000000000000000000000000a100000000000000000c110000000000040000002100000000e1000000000001000000000300000000000000080100000000000100000000040000000002
  | 7, 8 => 0x40103000000a100000000000000000000010000000001000000000400000000000000002100000004010400000841000000000002000000000100000000000000000000000004010300000000010000006100000000000200000061000000000004000000a10000000021000000000000000000000000000000020000000000000000000400000000000000084100000000000000000000010000000004
  | 7, 9 => 0x12100000000000000000000030000000000000000e100000000a10000000000000000000000000000000100000000020000000002000000000000000000000000002100000010c10300000000010000084100000000000200000000000000000002000000000100000000000000000000000000000000000000000000000004000000000000000000030000002100000000000200000000000000084100
  | 7, 10 => 0x1000000000000000061000000000000000000a10000000000000000006100000000000000000000000000000003000000000000000000010000040103000000a100000000000000000000000000006100000000a100000000e10000000801000000000001000000a10000000041030000000001000000e1000000000002000000e100000000e1000000000002000001210000000121000000000000
  | 7, 11 => 0x610000000000000000006100000000000000000061000000000000000000000000000000010000000000000001210000000000010000000002000000000400000000000000000000000000000000000000010000000004000000000000000121000000000002000000000200000000000000000000000000a100000000e10000000000000000000000000000000200000000000000000001
  | 7, 12 => 0x100000000000000000000000000000000000000000000006100000000000000000000020000002100000000000000000000000000000000000000000300000000000000000002000000e10000000000000000000002000000000200000841000000000001000000610000000c11000000000000000000000100000401030000000001000000000000000000020000080100
  | 7, 13 => 0x20000000000000008410000000000040000084100000000a10000000401040000000002000004010100000000010000000004000000000200000000000000000004000001210000000121000000000001000000000300000000040000000001000004010300000000020000000000000000610000000000020000002100000000a10000000000000000000001000000000100000000000000084100
  | 7, 14 => 0xe100000004010300000000040000000000000000000100000000010000000000000008410000000841000000000002000000210000000000030000000001000000000400000000030000000001000000000400000000000000000000000000e1000000000000000000000200000841000000040103000000a100000000e100000004010400000021000000000000000000000000000841000000000000
  | 7, 15 => 0x100000000000000000000000000000100000000040000000000000000a10000000000010000002100000000000000000000000000000002000000e1000000012100000001210000000401030000012100000000a100000000000000000061000000000001000000e1000000000002000000000200000000010000000000000000000000000121000000000001000000000000000000000000080100
  | 7, 16 => 0x100000121000000084100000004010400000121000000000000000000a10000000c1100000000e10000000c11000000000001000000e10000000000010000080100000001210000000000020000000001000000000200000000020000000002000001210000000000000000000004000000000000000000020000006100000000000200000121000000040103000000610000000801000000012100
  | 7, 17 => 0x4010400000c110000000000020000000002000008010000000000010000000000000000000000000841000000000001000000000200000000010000000002000000000100000000010000012100000000e10000000000020000000001000008410000000061000000000000000000210000000000000000000002000000e100000000000100000000020000000000000004010300000000020000012100
  | 7, 18 => 0x100000000000000002100000000000100000401030000040103000000000000000841000000084100000000000200000000000000040103000008010000000000020000000001000000000000000000010000000001000000a1000000006100000000000100000000040000000002000000000100000000010000000004000000000100000c1100000000610000000000020000000002
  | 7, 19 => 0x300000000040000000000000000000200000000030000000001000000a1000000000000000000000100000000030000000000000000e10000000000010000000002000000000300000841000000000000000000000000000000000000040103000000000100000121000000000003000000000000000000020000000004000000000000000000000000040104000000e10000000000000000000000
  | 7, 20 => 0x40104000004010400000000010000000004000008410000000401030000000001000000000200000841000000000000000000000400000841000000000000000000000000000061000000002100000000000000000000040000000002000001210000000401040000000000000001210000000000020000000001000000610000000000000000000002000000e100000000000100000000020000002100
  | 7, 21 => 0x2000001210000000000000000040104000000000300000000000000000000000000000200000000010000000002000000000100000401030000000004000000e100000008010000000000030000000000000000a1000000000002000000000000000000000021080200000000000200000121000000000002000008010000000121000000000000000000e100000000e1000000000000
  | 7, 22 => 0x84100000000000000000401010000000000000000000200000401040000000000000000610000000c110000000061000000000002000004010400000c110000000000020000000002000000e100000000000400000000000000000002000000000200000000020000000001000000610000000000010000006100000000000000000000020000040103
  | 7, 23 => 0x400000121000000000000000000000200000000000000040103000004010100000000000000000001000000000200000000010000000000000000e1000000000001000000000000000000010000012100000000000000000000020000000000000000210000000000010000000004000000000100000021000000084100000000000000000000030000000000000000000100000000030000000000
  | 7, 24 => 0x20000002100000000000400000801000000000000000000610000000401040000000000000000000000000841000000000002000000000300000000000000000002000008410000000000000000006100000000000000000841000000000000000000a100000000000000000841000000000002000000a100000010c103000000000400000000030000000002000000000000000401030000000002
  | 7, 25 => 0x1000000a1000000006100000000610000000000020000000002000000000100000000000000012100000000000000000841000000012100000000000300000000000000000003000000000200000000020000084100000000000200000000000000000002000000000300000841000000002100000000000200000000020000000001000001210000000000020000004103000000e1000000000000
  | 7, 26 => 0x841000000000001000000000000000000000000040101000000000400000000000000000001000000000400000061000000084100000000000000000000020000000003000000000000000021000000000000000000000000000000030000000000000000000200000000010000000002000000000000000121000000000000000000000100000000000000012100000000000100000000020000000004
  | 7, 27 => 0x30000000000000000000200000000020000000000000000000400000061000000000003000000000100000000030000000003000000a10000000000000000000002000000000000000000030000000001000008410000000000000000000000000000000100000000000000040104000008410000000000010000002100000000000000000121000000012100000000000000000000030000000002
  | 7, 28 => 0x401040000000002000000000200000000000000012100000010c10300000000000000000000000000a100000000000000000000010000000004000000000000000000000000000001000000000000000000000000000004000000000000000000030000012100000000000100000000000000000000000004010400000000000000000001000000a1000000012100000000a10000000000000000000002
  | 7, 29 => 0x10000000000000008410000000841000000000002000000610000000000000000000001000000000000000000000000000000000000000200000000000000000001000000210000000061000000000001000008410000000000020000000000000000000000000000020000000003000001210000000121000000040104000004010300000000000000000001000000e10000000000010000000001
  | 7, 30 => 0x61000000000002000000000200000061000000000002000001210000000401030000000001000000a10000000401030000084100000000000100000000000000000000000004010300000000000000000000000000e100000000a10000000000030000000001000000000000000021000000000000000004010300000000020000084100000000000000000801000000000002000004010400000c1100
  | 7, 31 => 0x10000040101000000000100000000020000000003000000000100000000000000000000000008410000000000010000000000000000000200000000000000000001000000000000000000000000000002000004010400000000010000000002000000000000000000000000000001000000000100000000010000000001000000000300000000010000040103000000a10000000000000000000000
  | 7, 32 => 0x61000000000001000000000400000000000000040101000000000000000401040000006100000000000200000401040000040103000000000000000121000000040101000000000100000000000000012100000004010400000401030000000001000000000100000000010000040103000000000100000000020000000000000000e100000000000100000000010000000000000010c1030000000003
  | 7, 33 => 0xe1000000000001000000000200000000000000002100000000000400000000040000000002000000e1000000000004000000000000000000000000000000000000a10000000000040000084100000000000000000000020000000003000000000100000121000000040103000008410000000000000000000003000000410300000401010000000001000000210000000401040000000000
  | 7, 34 => 0x80100000000000300000401040000000004000000e100000000000000000000010000000000000000000000000841000000000001000000000200000021000000000000000000210000000000000000000000000000000000000401040000000002000000000000000000030000040104000008410000000000000000000001000000000100000000000000000002000000000300000021000000000001
  | 7, 35 => 0x40103000004010300000000020000000001000000000100000061000000000001000010c103000000000200000000000000000000000000000200000000030000000000000000000000000000010000000000000000000000000121000000000000000000a10000000000000000000000000000a1000000000000000000000000000401040000006100000000a100000000000300000000000000000002
  | 7, 36 => 0x10000000004000000a1000000000001000000000300000000020000000001000000000300000000000000000000000000000200000000030000040104000000000100000000020000084100000000210000000000000000000001000004010100000021000000000000000000000200000c110000000000000000002100000000000100000801000000000000000000000300000000000000000003
  | 7, 37 => 0x40104000000000000000000040000040104000010c1030000000000000000000300000000000000040104000000a10000000000010000000004000000e1000000000001000000000000000000030000000004000000000200000000000000000003000004010400000000030000000001000008410000000000020000000002000000210000000000010000000001000000a10000000000020000000000
  | 7, 38 => 0xe1000000040103000000000000000000010000000002000000000200000061000000000003000004010100000000000000000003000000000100000000010000040103000000e10000000000000000000000000000610000000000010000040104000000000000000121000000000000000000000400000000020000000000000000000400000000000000000000000000000000000000020000040103
  | 7, 39 => 0x40101000000e1000000084100000004010400000121000000002100000000000400000000000000002100000000000400000000000000040103000000000200000000000000000001000000000000000000020000000003000000000000000000010000084100000004010400000000000000000001000004010400000000000000000000000000000200000000010000000002000000e1000000000002
  | 7, 40 => 0x30000000001000000000100000000020000040103000000a1000000000001000000000200000000000000000001000004010400000121000000040104000004010400000000010000040103000000210000000000000000000004000000a10000000000000000000004000000000300000000040000000002000000e1000000000001000000000100000000000000000004
  | 7, 41 => 0x4010400000c1100000000000200000000000000000003
  | 8, 0 => 0x100000000000000000000000000a10000000061000000000000000000000100000000040000000000000000000000000000010000000000000000000100000000030000000000000000000000000000000000000000000000000200000841000000000000000000000100000000010000000002000000e10000000000000000000000000000210000000000000000000002
  | 8, 1 => 0x3000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a100000000000000000000010000000001000000000100000121000000000000000000e10000000000020000000000000000000000000000000000000000000000000100000000000000000002000000000200000000000000000000
  | 8, 2 => 0x10000000000000000000300000000000000012100000000000100000000030000000000000008010000000000030000000002000000000400000000000000000003000000000000000000000000000001000000000000000000030000000000000000000000000000020000000000000000000000000000000000000000000000000000000000040000000000000000000100000000000000006100
  | 8, 3 => 0x10000000001000000000000000000000000000000000000000000000121000000000000000000e100000000000000000841000000002100000000000400000000000000000001000000000200000000000000000001000000000100000841000000000000000000000300000000000000000000000000000300000061000000000002000000000000000000040000000002
  | 8, 4 => 0x12100000000000000000000000000000000000000000200000000020000000003000000000000000000000000000000000000000000000000040000000004000000000000000000040000000000000000000400000000030000000000000000000200000000000000000000000000000000000000000000000000000000000400000000030000000000000000e10000000000000000000002000000a100
  | 8, 5 => 0x4000000000000000841000000000001000000000300000000000000000000000000000000000000010000000000000000000400000000000000000004000000000000000841000000000004000000000100000000020000000000000000000300000021000000000001000000000200000000000000000004000000000000000000000000000000000000000000000000000000000000
  | 8, 6 => 0xe10000000000030000000003000000000400000000010000000000000000210000000000000000000001000000000100000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000002000000000300000000000000000000000000000100000000000000000000000000a100
  | 8, 7 => 0x100000000040000000002000000000000000000010000000002000000000000000000030000000000000000610000000000040000000004000000000200000000000000000001000000a100000000000000000000000000000000000000000200000061000000000000000000000000000000010000000000000000000400000061000000000000000000210000000000000000000000
  | 8, 8 => 0x121000000000002000000a10000000000000000000000000000000300000000010000000000000000e100000000000000000000040000000000000000000200000000000000002100000000000000000000030000000004000000000200000000000000000004000000000000000000000000000000000000000000000000000000000000000000000400000000000000000002
  | 8, 9 => 0x2000000e100000000000100000000000000000000000000000200000000010000000000000000000000000000040000000001000000a10000000000020000000001000000000300000061000000000002000000000000000000010000006100000000210000000000040000000001000000000200000000000000000004000000000000000121000000000000000000000000000000000000000001
  | 8, 10 => 0x121000000000000000000000000000000010000012100000000000200000000000000000002000000000200000000000000000000000000000000000000000000000004000000000200000000000000000002000001210000000000020000000000000000000400000000030000000004000000000000000000010000000004000000000000000000030000000000000000000000000000000000000000
  | 8, 11 => 0x200000000030000000003000000000200000000000000000001000000000000000000000000000000000000000200000000010000000000000000e1000000000003000000000300000000030000000000000000000000000000040000000001000000000100000000000000000000000000000300000000010000000004000000000400000841000000000000000000e10000000c11000000000002
  | 8, 12 => 0x400000000000000000001000000000100000000030000000001000000000100000000020000000000000000000300000000000000000000000000000000000000010000000003000000000300000000030000000004000000000000000000040000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000
  | 8, 13 => 0x21000000000000000000000400000000040000000000000000000400000000010000000003000000000200000000040000000000000000000200000000030000000002000000000000000000000000000001000000000000000000040000000003000000000000000000010000000001000000000200000000000000000001000000000100000000030000000000000000000400000000000000000003
  | 8, 14 => 0x3000000000100000000000000000001000000000300000000000000000002000000000300000000000000000000000000a1000000000001000000000000000000000000000000000000000200000000000000000003000000a1000000000000000000000400000000030000000001000000000000000000030000002100000000000100000000000000000003000000000200000000030000000004
  | 8, 15 => 0x30000000004000000000300000000040000000001000000000400000000040000000003000008410000000000040000000000000000000000000000020000000000000000000000000000010000000000000000000000000000040000000000000000000300000000030000000002000000000300000000010000000002000000000400000000020000000000000000000100000841000000000000
  | 8, 16 => 0x1000000000200000000020000000004000000610000000000040000000003000000000000000000010000000003000000000100000000040000000000000008410000000000020000000002
  | 9, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 7 s ws hint
  | 1 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 2 => checkCutEntry dom_92 roots_92 5 s ws hint
  | 3 => checkCutEntry dom_63 roots_63 7 s ws hint
  | 4 => checkCutEntry dom_119 roots_119 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 40 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_92 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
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
private theorem z5_80 : ∀ i, 80 ≤ i → i < 88 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 80 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 88 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80)))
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
private theorem z6 : ∀ i, 0 ≤ i → i < 896 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208)))) (range_split (range_split (range_split z6_224 (range_split z6_240 z6_256)) (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320))) (range_split (range_split z6_336 (range_split z6_352 z6_368)) (range_split (range_split z6_384 z6_400) (range_split z6_416 z6_432))))) (range_split (range_split (range_split (range_split z6_448 (range_split z6_464 z6_480)) (range_split (range_split z6_496 z6_512) (range_split z6_528 z6_544))) (range_split (range_split z6_560 (range_split z6_576 z6_592)) (range_split (range_split z6_608 z6_624) (range_split z6_640 z6_656)))) (range_split (range_split (range_split z6_672 (range_split z6_688 z6_704)) (range_split (range_split z6_720 z6_736) (range_split z6_752 z6_768))) (range_split (range_split z6_784 (range_split z6_800 z6_816)) (range_split (range_split z6_832 z6_848) (range_split z6_864 z6_880))))))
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
private theorem z7_1328 : ∀ i, 1328 ≤ i → i < 1343 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 1328 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1343 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split z7_288 (range_split z7_304 z7_320))))) (range_split (range_split (range_split (range_split z7_336 z7_352) (range_split z7_368 (range_split z7_384 z7_400))) (range_split (range_split z7_416 z7_432) (range_split z7_448 (range_split z7_464 z7_480)))) (range_split (range_split (range_split z7_496 z7_512) (range_split z7_528 (range_split z7_544 z7_560))) (range_split (range_split z7_576 (range_split z7_592 z7_608)) (range_split z7_624 (range_split z7_640 z7_656)))))) (range_split (range_split (range_split (range_split (range_split z7_672 z7_688) (range_split z7_704 (range_split z7_720 z7_736))) (range_split (range_split z7_752 z7_768) (range_split z7_784 (range_split z7_800 z7_816)))) (range_split (range_split (range_split z7_832 z7_848) (range_split z7_864 (range_split z7_880 z7_896))) (range_split (range_split z7_912 (range_split z7_928 z7_944)) (range_split z7_960 (range_split z7_976 z7_992))))) (range_split (range_split (range_split (range_split z7_1008 z7_1024) (range_split z7_1040 (range_split z7_1056 z7_1072))) (range_split (range_split z7_1088 z7_1104) (range_split z7_1120 (range_split z7_1136 z7_1152)))) (range_split (range_split (range_split z7_1168 z7_1184) (range_split z7_1200 (range_split z7_1216 z7_1232))) (range_split (range_split z7_1248 (range_split z7_1264 z7_1280)) (range_split z7_1296 (range_split z7_1312 z7_1328)))))))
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
private theorem z8_560 : ∀ i, 560 ≤ i → i < 566 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 560 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 566 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)) (range_split (range_split z8_208 z8_224) (range_split z8_240 (range_split z8_256 z8_272))))) (range_split (range_split (range_split (range_split z8_288 z8_304) (range_split z8_320 z8_336)) (range_split (range_split z8_352 z8_368) (range_split z8_384 (range_split z8_400 z8_416)))) (range_split (range_split (range_split z8_432 z8_448) (range_split z8_464 z8_480)) (range_split (range_split z8_496 z8_512) (range_split z8_528 (range_split z8_544 z8_560))))))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920919120668671629932934201344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [3, 11]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [2, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [10, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_100607__k11_aux

theorem PEqualNP.Outside.V_meta_100607__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920919120668671629932934201344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920919120668671629932934201344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100607__k11_aux.upper, PEqualNP.Outside.V_meta_100607__k11_aux.lower⟩
