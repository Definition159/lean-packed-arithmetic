import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Ring

open Finset Polynomial

namespace PackedArithmetic

def pack (bits : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => pack bits f n + (f n <<< (bits*n))

theorem join (bits : ℕ) (f : ℕ → ℕ) (a b : ℕ) :
    pack bits f (a+b)=pack bits f a+(pack bits (fun i => f (a+i)) b <<< (bits*a)) := by
  induction b with
  | zero => simp [pack]
  | succ b ih =>
    change pack bits f (a+b)+(f (a+b) <<< (bits*(a+b)))=
      pack bits f a+((pack bits (fun i => f (a+i)) b+(f (a+b) <<< (bits*b))) <<< (bits*a))
    rw [ih]
    simp only [Nat.shiftLeft_eq,Nat.mul_add,pow_add]
    ring

theorem fits (bits n : ℕ) (f : ℕ → ℕ) (bound : ∀ i<n,f i<2^bits) :
    pack bits f n<2^(bits*n) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    have prev:=ih (fun i hi => bound i (Nat.lt_succ_of_lt hi))
    have here:=bound n (Nat.lt_succ_self n)
    rw [pack,Nat.shiftLeft_eq,Nat.mul_succ,pow_add,Nat.mul_comm (2^(bits*n)) (2^bits)]
    calc
      _ < 2^(bits*n)+f n*2^(bits*n) := Nat.add_lt_add_right prev _
      _ = (f n+1)*2^(bits*n) := by rw [Nat.succ_mul,Nat.add_comm]
      _ ≤ 2^bits*2^(bits*n) := Nat.mul_le_mul_right _ here

def convert (source target : ℕ) : ℕ → ℕ → ℕ
  | 0,w => w
  | depth+1,w =>
    let n:=2^depth
    let offset:=source*n
    let lo:=w &&& ((1 <<< offset)-1)
    let hi:=w >>> offset
    convert source target depth lo+((convert source target depth hi) <<< (target*n))

private theorem take_low {a b k : ℕ} (small : a<2^k) :
    (a+(b <<< k)) &&& ((1 <<< k)-1)=a := by
  rw [Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftLeft_eq,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt small]

private theorem take_high {a b k : ℕ} (small : a<2^k) : (a+(b <<< k)) >>> k=b := by
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt small,Nat.zero_add]

theorem convert_eq (source target depth : ℕ) (f : ℕ → ℕ) (bound : ∀ i<2^depth,f i<2^source) :
    convert source target depth (pack source f (2^depth))=pack target f (2^depth) := by
  induction depth generalizing f with
  | zero => simp [convert,pack]
  | succ d ih =>
    let n:=2^d
    have len : 2^(d+1)=n+n := (pow_succ' 2 d).trans (two_mul n)
    have left : ∀ i<n,f i<2^source := fun i hi => bound i (by rw [len]; omega)
    have right : ∀ i<n,f (n+i)<2^source := fun i hi => bound (n+i) (by rw [len]; omega)
    have small:=fits source n f left
    rw [convert,len,join source f n n,join target f n n,take_low small,take_high small,ih f left,
      ih (fun i => f (n+i)) right]

def slot (bits w i : ℕ) := (w >>> (bits*i))%2^bits

theorem pack_slots (bits w n : ℕ) : pack bits (slot bits w) n=w%2^(bits*n) := by
  induction n with
  | zero => simp [pack,Nat.mod_one]
  | succ n ih =>
    rw [pack,ih,slot,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.mul_succ,pow_add,Nat.mod_mul]
    rw [Nat.mul_comm (2^(bits*n))]

theorem pack_sum (bits : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    pack bits f n=∑ i ∈ range n,f i*(2^bits)^i := by
  induction n with
  | zero => simp [pack]
  | succ n ih => rw [pack,sum_range_succ,ih,Nat.shiftLeft_eq,pow_mul]

theorem evaluated (bits : ℕ) (p : ℕ[X]) (n : ℕ) (bound : ∀ i<n,p.coeff i<2^bits) :
    p.eval (2^bits)%2^(bits*n)=pack bits p.coeff n := by
  let m:=max n (p.natDegree+1)
  have degree : p.natDegree<m := (Nat.lt_succ_self _).trans_le (le_max_right _ _)
  have length : n+(m-n)=m := Nat.add_sub_of_le (le_max_left _ _)
  rw [eval_eq_sum_range' degree,←pack_sum,←length,join,Nat.shiftLeft_eq,Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (fits bits n _ bound)]

theorem shorten (bits x : ℕ) {m n : ℕ} (fits : n≤m) : x%2^(bits*m)%2^(bits*n)=x%2^(bits*n) :=
  Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (Nat.mul_le_mul_left _ fits))

theorem product {p z : ℕ[X]} {bits n m t : ℕ} (pn : n≤m) (zn : n≤t)
    (ps : ∀ i<m,p.coeff i<2^bits) (zs : ∀ i<t,z.coeff i<2^bits)
    (xs : ∀ i<n,(p*z).coeff i<2^bits) :
    (pack bits p.coeff m%2^(bits*n)*(pack bits z.coeff t%2^(bits*n)))%2^(bits*n)=pack bits (p*z).coeff n := by
  rw [←evaluated bits p m ps,←evaluated bits z t zs,shorten bits _ pn,shorten bits _ zn,
    ←Nat.mul_mod,←eval_mul,evaluated bits (p*z) n xs]

end PackedArithmetic
